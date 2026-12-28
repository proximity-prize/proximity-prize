import ProximityPrize.SubmissionBinaryLower.NarrowStart67
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open scoped BigOperators Classical
noncomputable section
section RectAndAxis61
variable {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}
private theorem aL {m:ℕ} (hn:h ≠ 0) (v:Fin (m+1)->F[X])
  (cap:∀ i,(v i).natDegree < h.natDegree) (z:(∑ i,h ^ i.val*v i)=0) :
  ∀ i,v i=0:=by
 intro i
 by_contra hi
 have ne:(Finset.univ.filter (fun j => v j ≠ 0)).Nonempty:=
  ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
 obtain ⟨j,hj,mx⟩:=Finset.exists_max_image _ (fun t => t.val) ne
 have nz:v j ≠ 0:=(Finset.mem_filter.mp hj).2
 have dn:=natDegree_mul (pow_ne_zero j.val hn) nz
 rw [natDegree_pow] at dn
 have e:=congrArg (fun q:F[X] => q.coeff (h ^ j.val*v j).natDegree) z
 rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single j] at e
 ·exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn) nz)) (by
   rwa [coeff_natDegree] at e)
 ·intro k _ kj
  by_cases zk:v k=0
  ·rw [zk,mul_zero,coeff_zero]
  have le:=mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zk⟩)
  have lt:k.val+1<=j.val:=by have ne' : k.val ≠ j.val:=fun t => kj (Fin.ext t);omega
  have t:=Nat.mul_le_mul_right h.natDegree lt
  rw [add_mul,one_mul] at t
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow,dn]
  have:=cap k
  omega
 ·simp
theorem Frame.u4e (f:Frame S P D h l p) (hd:h.natDegree=D) (_hp:0 < D) (c:ℕ)
  (cc:max S.e.natDegree p.natDegree<=c) :
  Packed S 1 0 c (1:F[X])/\Packed S 1 0 c h:=by
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw [map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h - here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw [f.ej,eval₂_add,eval₂_mul] at hJ
  simp only [pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw [f.high R σ x y]
  linear_combination hJ
 exact ⟨e0,e1⟩
theorem Frame.uDGl (f:Frame S P D h l p) (hd:h.natDegree=D)
  (m n k c r M:ℕ) (cc:max S.e.natDegree p.natDegree<=c)
  (dk:k < D) (du:m*D+k < S.U.natDegree)
  (pos:0 < r) (low:r<=P) (high:m*D+n*S.U.natDegree+k < (M+1)*r)
  (count:(m*c+k + 1)*r < (m+1)*(n+1)*(k+1)):Cut S M:=by
 have hn:h ≠ 0:=by intro z;rw [z,natDegree_zero] at hd;omega
 obtain ⟨e0,e1⟩:=f.u4e hd (by omega) c cc
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e ^ S.ℓ).natDegree<=S.U.natDegree:=by rw [natDegree_pow,f.len,f.top];omega
 let v:=S.e ^ S.ℓ
 let B (z:Fin (n+1) × Fin (m+1) × Fin (k+1)):F[X]:=
  h ^ z.2.1.val*Polynomial.X ^ z.2.2.val*S.U ^ z.1.val*v ^ (n - z.1.val)
 have pk (z):Packed S m (n*S.ℓ) (m*c+k) (B z):=by
  have p1:Packed S m 0 (m*c) (h ^ z.2.1.val):=by
   have q:=(e0.pow (m - z.2.1.val)).mul (e1.pow z.2.1.val)
   have hz:z.2.1.val<=m:=by omega
   simp only [one_pow,one_mul,mul_one,mul_zero,zero_add] at q
   rw [← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2:Packed S m 0 (m*c+k) (h ^ z.2.1.val*Polynomial.X ^ z.2.2.val):=
   (p1.shift z.2.2.val).raise (by omega)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n - z.1.val))
  simp only [mul_zero,add_zero,zero_add] at u
  rw [← add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z):(B z).natDegree<=m*D+n*S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw [add_assoc]
  have d1:(h ^ z.2.1.val*Polynomial.X ^ z.2.2.val).natDegree<=m*D+k:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,hd,natDegree_X_pow]
   exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (by omega)
  have d2:(S.U ^ z.1.val).natDegree+(v ^ (n - z.1.val)).natDegree<=n*S.U.natDegree:=by
   rw [natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
   rw [← add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
  omega
 have inj (w:Fin (n+1) × Fin (m+1) × Fin (k+1)->F) (ne:w ≠ 0) :
   (∑ z,C (w z)*B z) ≠ 0:=by
  let rrow (j:Fin (n+1)) (i:Fin (m+1)):F[X]:=row (fun t => w (j,i,t))
  let W (j:Fin (n+1)):F[X]:= ∑ i:Fin (m+1),h ^ i.val*rrow j i
  have dW (j):(W j).natDegree < S.U.natDegree:=by
   apply lt_of_le_of_lt _ du
   apply natDegree_sum_le_of_forall_le
   intro i _
   apply natDegree_mul_le.trans
   rw [natDegree_pow,hd]
   exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (row_deg _)
  have pass (j) (bl:S.U ∣ W j):W j=0:=by
   by_contra hnz
   exact (not_le_of_gt (dW j)) (natDegree_le_of_dvd bl hnz)
  intro zero
  have rev:(∑ j:Fin (n+1),W (Fin.rev j)*v ^ j.val*S.U ^ (n - j.val)) =
    ∑ j:Fin (n+1),W j*S.U ^ j.val*v ^ (n - j.val):=by
   rw [← Equiv.sum_comp (Fin.revPerm)]
   apply Finset.sum_congr rfl
   intro j _
   simp only [Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev,Nat.add_sub_add_right]
   have hj:j.val<=n:=by omega
   rw [Nat.sub_sub_self hj]
   ring
  have bf:(∑ j:Fin (n+1),W j*S.U ^ j.val*v ^ (n - j.val))=0:=by
   rw [← zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw [Finset.sum_mul,Finset.sum_mul,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   unfold rrow row
   rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  rw [← rev] at bf
  have zrev:=uk4.layers f.un f.redU n (fun j => W (Fin.rev j))
   (fun j => pass (Fin.rev j)) bf
  have zW:∀ j,W j=0:=fun j => by simpa [Fin.rev_rev] using zrev (Fin.rev j)
  apply ne
  funext ⟨j,i,t⟩
  have zi:=aL hn (rrow j) (fun a => (row_deg _).trans_lt (by rwa [hd])) (zW j) i
  exact row_zero _ zi t
 have nc:(m*c+k + 1)*r < Fintype.card (Fin (n+1) × Fin (m+1) × Fin (k+1)):=by
  simp only [Fintype.card_prod,Fintype.card_fin]
  have:=count
  nlinarith
 obtain ⟨g,gn,dg,w⟩:=YKU S B m (n*S.ℓ) (m*c+k) r _ pk top inj
  (by rwa [f.len]) nc
 exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
end RectAndAxis61
namespace uADQ
variable {F:Type} [Field F]
def kEk:List BF64:=
 [elt 90132330843689587,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,
  elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,
  elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb]
def kEl:List BF64:=
 [elt 0x81f822acbd5db42c,elt 0xa94204003fb67fbf,elt 0x3c6495f85f3f2d1c,
  elt 0xb8c651b25127c18b,elt 0xec3674ece640f440,1]
theorem kEm [CharP F 2] (η : BF64 →+* F) :
  linear η high6=linear η kEk+(linear η kEl) ^ 256:=by
 have h:high6=plus kEk (shift 8 kEl):=by decide +kernel
 rw [show (256:ℕ)=2 ^ 8 by decide,ujc,h]
 unfold linear
 rw [lplus]
section BitHelpers
variable [CharP F 2]
private def a8 (lo hi:ℕ) (f:F[X]):Prop:=
 ∀ n:ℕ,f.coeff n ≠ 0-> ∃ k:ℕ,lo<=k/\k<=hi/\n=2 ^ k
private theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m ≠ 0) :
  ∃ i j:ℕ,i+j=m/\p.coeff i ≠ 0/\q.coeff j ≠ 0:=by
 rw [coeff_mul] at h
 obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private theorem aD (η : BF64 →+* F) (xs:List BF64) :
    (linear η xs).coeff 0=0:=by
  have bf:∀ (ys:List BF64) (q:F[X]),q.coeff 0=0 →
      (ucw.leval (C.comp η) ys q).coeff 0=0:=by
    intro ys
    induction ys with
    | nil => intro q _;simp [ucw.leval]
    | cons a as iha =>
      intro q hq
      rw [ucw.leval,coeff_add,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
      simp only [RingHom.comp_apply,coeff_C_zero,hq,mul_zero,zero_add]
      exact iha (q ^ 2) (by rw [_root_.sq,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,hq,mul_zero])
  exact bf xs Polynomial.X (by simp)
private theorem aq (η : BF64 →+* F) (xs:List BF64) (hi:ℕ) (hl:xs.length<=hi+1) :
  a8 0 hi (linear η xs):=by
 intro n hn
 have hdeg:n<=2 ^ hi:=(le_natDegree_of_ne_zero hn).trans (ujC η xs hi hl)
 have bf:0 < n:=by
  by_contra! h0
  have hz:n=0:=by omega
  subst hz
  exact hn (aD η xs)
 obtain ⟨k,hk⟩:=ueW η xs n bf hn
 have bl:k<=hi:=(Nat.pow_le_pow_iff_right (by decide:1 < (2:ℕ))).mp (hk ▸ hdeg)
 exact ⟨k,Nat.zero_le k,bl,hk⟩
private theorem ai {lo hi:ℕ} {f:F[X]} (hf:a8 lo hi f) :
  a8 (lo+1) (hi+1) (f ^ 2):=by
 intro n hn
 obtain ⟨j,hj,hc⟩:=uiL f 1 n (by simpa using hn)
 obtain ⟨k,hlo,hhi,rfl⟩:=hf j hc
 refine ⟨k+1,by omega,by omega,?_⟩
 rw [pow_succ',Nat.mul_comm]
 simpa using hj
private theorem av {lo hi:ℕ} {f:F[X]} (hf:a8 lo hi f) :
  a8 (lo+2) (hi+2) (f ^ 4):=by
 have h:=ai (ai hf)
 rwa [← pow_mul] at h
private theorem aM (u:F[X]) (q:ℕ) :
  (u ^ 256).coeff (256*q)=u.coeff q ^ 256:=by
 have eq:u = ∑ n ∈ u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
 conv_lhs => rw [eq]
 rw [show (256:ℕ)=2 ^ 8 by decide,sum_pow_char_pow,finsetSum_coeff]
 by_cases hq:q ∈ u.support
 ·rw [Finset.sum_eq_single q]
  ·simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm q (2 ^ 8))]
  ·intro b _ bf
   simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2 ^ 8 ≠ 2 ^ 8*q by omega)]
  ·intro h;exact absurd hq h
 ·rw [Finset.sum_eq_zero]
  ·have hz:u.coeff q=0:=notMem_support_iff.mp hq
   rw [hz,zero_pow (by decide:(2:ℕ) ^ 8 ≠ 0)]
  ·intro b hb
   have bf:b ≠ q:=fun h => hq (h ▸ hb)
   simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2 ^ 8 ≠ 2 ^ 8*q by omega)]
private theorem aN {u v:F[X]} {n:ℕ}
  (hn:(u ^ 256*v).coeff n ≠ 0) :
  ∃ k j:ℕ,256*k+j=n/\u.coeff k ≠ 0/\v.coeff j ≠ 0:=by
 obtain ⟨a,j,e,ha,hj⟩:=factor hn
 obtain ⟨k,hk,bf⟩:=uiL u 8 a (by simpa using ha)
 exact ⟨k,j,by norm_num at hk;omega,bf,hj⟩
private theorem uwf {u v P:F[X]} {q r s D:ℕ}
  (dv:v.natDegree<=D) (hs:s<=D) (hr:r+s < 256)
  (clean:∀ e d:ℕ,d<=D->P.coeff e ≠ 0->(e+d) % 256=r+s->e=r/\d=s) :
  (u ^ 256*v * P).coeff (256*q+(r+s))=u.coeff q ^ 256*v.coeff s*P.coeff r:=by
 rw [mul_assoc,coeff_mul]
 rw [Finset.sum_eq_single (256*q,r+s)]
 ·rw [aM,coeff_mul,Finset.sum_eq_single (s,r)]
  ·ring
  ·rintro ⟨d,e⟩ mem ne
   have bm:d+e=r+s:=Finset.mem_antidiagonal.mp mem
   by_cases bf:v.coeff d=0
   ·rw [bf,zero_mul]
   by_cases bl:P.coeff e=0
   ·rw [bl,mul_zero]
   have hd:d<=D:=(le_natDegree_of_ne_zero bf).trans dv
   obtain ⟨rfl,rfl⟩:=clean e d hd bl (by rw [add_comm,bm,Nat.mod_eq_of_lt hr])
   exact absurd rfl ne
  ·intro h;exact absurd (Finset.mem_antidiagonal.mpr (add_comm s r)) h
 ·rintro ⟨a,b⟩ mem ne
  have hab:a+b=256*q+(r+s):=Finset.mem_antidiagonal.mp mem
  by_cases ha:(u ^ 256).coeff a=0
  ·rw [ha,zero_mul]
  by_cases hb:(v*P).coeff b=0
  ·rw [hb,mul_zero]
  obtain ⟨m,hm,_⟩:=uiL u 8 a (by simpa using ha)
  obtain ⟨d,e,bm,bf,bl⟩:=factor hb
  have hd:d<=D:=(le_natDegree_of_ne_zero bf).trans dv
  have bo:(e+d) % 256=r+s:=by
   have ha' : a=256*m:=by norm_num at hm;omega
   have:b % 256=(r+s) % 256:=by omega
   rw [Nat.mod_eq_of_lt hr] at this
   rwa [add_comm,bm]
  obtain ⟨her,hds⟩:=clean e d hd bl bo
  have bt:b=r+s:=by omega
  have bq:a=256*q:=by omega
  exact absurd (Prod.ext bq bt) ne
 ·intro h;exact absurd (Finset.mem_antidiagonal.mpr (rfl:256*q+(r+s)=256*q+(r+s))) h
private theorem am {u v P:F[X]} {q r s D:ℕ}
  (dv:v.natDegree<=D) (hr:r+s < 256)
  (miss:∀ e d:ℕ,d<=D->P.coeff e ≠ 0->(e+d) % 256 ≠ r+s) :
  (u ^ 256*v * P).coeff (256*q+(r+s))=0:=by
 rw [mul_assoc]
 by_contra hnz
 obtain ⟨k,b,e,_,hb⟩:=aN hnz
 obtain ⟨d,ep,bl,bm,bo⟩:=factor hb
 have hd:d<=D:=(le_natDegree_of_ne_zero bm).trans dv
 have bf:(ep+d) % 256=r+s:=by
  have:b % 256=(r+s) % 256:=by omega
  rw [Nat.mod_eq_of_lt hr] at this
  rwa [add_comm,bl]
 exact miss ep d hd bo bf
private theorem uxx {u v:F[X]} {q r s D:ℕ}
  (dv:v.natDegree<=D) (hr:r+s < 256) (hlo:D < r+s) :
  (u ^ 256*v).coeff (256*q+(r+s))=0:=by
 have h:=am (u:=u) (v:=v) (P:=1) (q:=q) (r:=r) (s:=s)
  (D:=D) dv hr (by
   intro e d hd h1
   have he:e=0:=by
    by_contra hne
    exact h1 (by simp [coeff_one,hne])
   subst he;omega)
 simpa using h
private def ab (xs:List BF64) (sh:ℕ) (k:ℕ):BF64:=
 if k < sh then 0 else (YKN xs (k - sh)) ^ (2 ^ sh)
private theorem uyz (η : BF64 →+* F) (xs:List BF64) (sh k:ℕ) :
  ((linear η xs) ^ (2 ^ sh)).coeff (2 ^ k) = η (ab xs sh k):=by
 let p:=linear η xs
 have eq:p = ∑ n ∈ p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 change (p ^ (2 ^ sh)).coeff (2 ^ k)=_
 conv_lhs => rw [eq]
 rw [sum_pow_char_pow,finsetSum_coeff]
 unfold ab
 by_cases h:k < sh
 ·rw [if_pos h,map_zero]
  apply Finset.sum_eq_zero
  intro n hn
  have bm:0 < n:=by
   by_contra! h0
   have hz:n=0:=by omega
   subst hz
   exact (mem_support_iff.mp hn) (aD η xs)
  have hlt:2 ^ k < 2 ^ sh:=Nat.pow_lt_pow_right (by decide:1 < 2) h
  have hge:2 ^ sh<=n*2 ^ sh:=Nat.le_mul_of_pos_left _ bm
  simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show n*2 ^ sh ≠ 2 ^ k by omega)]
 ·rw [if_neg h,map_pow]
  have bf:2 ^ (k - sh)*2 ^ sh=2 ^ k:=by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  by_cases hmem:2 ^ (k - sh) ∈ p.support
  ·rw [Finset.sum_eq_single (2 ^ (k - sh))]
   ·simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos bf,p,uek]
   ·intro b _ hb
    have bl:b*2 ^ sh ≠ 2 ^ k:=fun heq =>
     hb (Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2 ^ sh) (heq.trans bf.symm))
    simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg bl]
   ·intro h';exact absurd hmem h'
  ·rw [Finset.sum_eq_zero]
   ·have hz:p.coeff (2 ^ (k - sh))=0:=notMem_support_iff.mp hmem
    simp only [p,uek] at hz
    rw [hz,zero_pow (by positivity)]
   ·intro b hb
    have bl:b*2 ^ sh ≠ 2 ^ k:=fun heq =>
     hmem ((Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2 ^ sh) (heq.trans bf.symm)) ▸ hb)
    simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg bl]
private theorem aO {p q r:F[X]} {lo1 bt lo2 hi2 lo3 hi3:ℕ}
  (hp:a8 lo1 bt p) (hq:a8 lo2 hi2 q) (hr:a8 lo3 hi3 r)
  {a b c:ℕ} (ha:a < b) (hb:b < c) :
  (p*q * r).coeff (2 ^ a+2 ^ b+2 ^ c) =
   (p.coeff (2 ^ a)*q.coeff (2 ^ b)+p.coeff (2 ^ b)*q.coeff (2 ^ a))*r.coeff (2 ^ c) +
   (p.coeff (2 ^ a)*q.coeff (2 ^ c)+p.coeff (2 ^ c)*q.coeff (2 ^ a))*r.coeff (2 ^ b) +
   (p.coeff (2 ^ b)*q.coeff (2 ^ c)+p.coeff (2 ^ c)*q.coeff (2 ^ b))*r.coeff (2 ^ a):=by
 have pair_uniq:∀ x y u v:ℕ,x < y->2 ^ u+2 ^ v=2 ^ x+2 ^ y →
   (u=x/\v=y)\/(u=y/\v=x):=by
  intro x y u v bf bq
  have hm:max u v=y:=by
   have bH:y<=max u v:=by
    by_contra! hlt
    have hu:2 ^ u<=2 ^ (y - 1):=Nat.pow_le_pow_right (by decide) (by omega)
    have hv:2 ^ v<=2 ^ (y - 1):=Nat.pow_le_pow_right (by decide) (by omega)
    have:2 ^ y=2*2 ^ (y - 1):=by
     conv_lhs => rw [← Nat.sub_add_cancel (by omega:1<=y),pow_succ']
    have:0 < 2 ^ x:=by positivity
    omega
   have bu:max u v<=y:=by
    by_contra! hgt
    have bx:2 ^ (y+1)<=2 ^ max u v:=Nat.pow_le_pow_right (by decide) (by omega)
    have hle2:2 ^ max u v<=2 ^ u+2 ^ v:=by
     rcases le_total u v with h|h <;> simp [max_eq_left,max_eq_right,h]
    have hx' : 2 ^ x < 2 ^ y:=Nat.pow_lt_pow_right (by decide) bf
    have:2 ^ (y+1)=2*2 ^ y:=by rw [pow_succ']
    omega
   omega
  rcases le_total u v with h|h
  ·rw [max_eq_right h] at hm;subst hm
   have bG:2 ^ u=2 ^ x:=by omega
   exact .inl ⟨Nat.pow_right_injective (by decide:1 < 2) bG,rfl⟩
  ·rw [max_eq_left h] at hm;subst hm
   have bC:2 ^ v=2 ^ x:=by omega
   exact .inr ⟨rfl,Nat.pow_right_injective (by decide:1 < 2) bC⟩
 have pow_uniq:∀ i j k:ℕ,2 ^ i+2 ^ j+2 ^ k=2 ^ a+2 ^ b+2 ^ c →
   (i=a/\j=b/\k=c)\/(i=b/\j=a/\k=c)\/
   (i=a/\j=c/\k=b)\/(i=c/\j=a/\k=b)\/
   (i=b/\j=c/\k=a)\/(i=c/\j=b/\k=a):=by
  intro i j k heq
  have hmax:max i (max j k)=c:=by
   have lt2 (x:ℕ) (hx:x < c):2 ^ x<=2 ^ (c - 1):=
    Nat.pow_le_pow_right (by decide) (by omega)
   have bH:c<=max i (max j k):=by
    by_contra! hlt
    have bt:i<=c - 1:=by omega
    have bD:j<=c - 1:=by omega
    have bE:k<=c - 1:=by omega
    have hc:2 ^ c=2*2 ^ (c - 1):=by
     conv_lhs => rw [← Nat.sub_add_cancel (by omega:1<=c),pow_succ']
    have bA:2 ^ (c - 1)=2*2 ^ (c - 2):=by
     conv_lhs => rw [show c - 1=(c - 2)+1 by omega,pow_succ']
    have noPowEq:∀ x:ℕ,2 ^ x ≠ 2 ^ a+2 ^ b:=by
     intro x hx
     have h2a:2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by decide) ha
     have hxb:b < x:=by
      by_contra! bu
      have:2 ^ x<=2 ^ b:=Nat.pow_le_pow_right (by decide) bu
      have:0 < 2 ^ a:=by positivity
      omega
     have:2 ^ (b+1)<=2 ^ x:=Nat.pow_le_pow_right (by decide) (by omega)
     have:2 ^ (b+1)=2*2 ^ b:=by rw [pow_succ']
     omega
    by_cases h1:i=c - 1/\j=c - 1
    ·rw [h1.1,h1.2] at heq;exact noPowEq k (by omega)
    by_cases h2:i=c - 1/\k=c - 1
    ·rw [h2.1,h2.2] at heq;exact noPowEq j (by omega)
    by_cases h3:j=c - 1/\k=c - 1
    ·rw [h3.1,h3.2] at heq;exact noPowEq i (by omega)
    have bl:2 ^ i+2 ^ j+2 ^ k<=2 ^ c:=by
     have bnd (u v w:ℕ) (hu:u<=c - 1) (hv:v<=c - 2) (hw:w<=c - 2) :
       2 ^ u+2 ^ v+2 ^ w<=2 ^ c:=by
      have:=Nat.pow_le_pow_right (by decide:1<=2) hu
      have:=Nat.pow_le_pow_right (by decide:1<=2) hv
      have:=Nat.pow_le_pow_right (by decide:1<=2) hw
      linarith only [hc,bA,‹2 ^ u<=2 ^ (c - 1)›,‹2 ^ v<=2 ^ (c - 2)›,‹2 ^ w<=2 ^ (c - 2)›]
     by_cases hic:i=c - 1
     ·exact bnd i j k bt (by omega) (by omega)
     by_cases hjc:j=c - 1
     ·have:=bnd j i k bD (by omega) (by omega);omega
     ·have:=bnd k i j bE (by omega) (by omega);omega
    have bo:0 < 2 ^ a:=by positivity
    have bm:0 < 2 ^ b:=by positivity
    linarith only [heq,bl,bo,bm]
   have bu:max i (max j k)<=c:=by
    by_contra! hgt
    have bx:2 ^ (c+1)<=2 ^ max i (max j k):=
     Nat.pow_le_pow_right (by decide) (by omega)
    have hle3:2 ^ max i (max j k)<=2 ^ i+2 ^ j+2 ^ k:=by
     rcases le_total i (max j k) with h1|h1
     ·rw [max_eq_right h1]
      rcases le_total j k with h2|h2
      ·rw [max_eq_right h2];exact Nat.le_add_left _ _
      ·rw [max_eq_left h2];exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
     ·rw [max_eq_left h1];exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have ha' : 2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by decide) ha
    have hc1:2 ^ (c+1)=2*2 ^ c:=by rw [pow_succ']
    have hba:2 ^ a+2 ^ b < 2 ^ c:=by
     have:2 ^ b<=2 ^ (c - 1):=Nat.pow_le_pow_right (by decide) (by omega)
     have:2 ^ c=2*2 ^ (c - 1):=by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega:1<=c),pow_succ']
     omega
    omega
   omega
  by_cases hk:k=c
  ·subst hk
   rcases pair_uniq a b i j ha (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  by_cases hj:j=c
  ·subst hj
   rcases pair_uniq a b i k ha (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  have hi:i=c:=by omega
  subst hi
  rcases pair_uniq a b j k ha (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
 let S:Finset (ℕ × ℕ):= {(2 ^ a+2 ^ b,2 ^ c),(2 ^ a+2 ^ c,2 ^ b),(2 ^ b+2 ^ c,2 ^ a)}
 have sub:S ⊆ Finset.antidiagonal (2 ^ a+2 ^ b+2 ^ c):=by
  intro z hz
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> apply Finset.mem_antidiagonal.mpr <;> dsimp only <;> omega
 have pair2 (x y:ℕ) (bf:x < y) :
   (p*q).coeff (2 ^ x+2 ^ y)=p.coeff (2 ^ x)*q.coeff (2 ^ y)+p.coeff (2 ^ y)*q.coeff (2 ^ x):=by
  let T:Finset (ℕ × ℕ):= {(2 ^ x,2 ^ y),(2 ^ y,2 ^ x)}
  have subT:T ⊆ Finset.antidiagonal (2 ^ x+2 ^ y):=by
   intro z hz
   simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
   rcases hz with rfl|rfl <;> apply Finset.mem_antidiagonal.mpr <;> dsimp only <;> omega
  rw [coeff_mul,← Finset.sum_subset subT]
  ·have bF:(2:ℕ) ^ x ≠ 2 ^ y:=(Nat.pow_lt_pow_right (by decide) bf).ne
   simp [T,bF]
  ·rintro ⟨u,v⟩ mem out
   have bq:u+v=2 ^ x+2 ^ y:=Finset.mem_antidiagonal.mp mem
   simp only [T,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
   by_contra nz
   obtain ⟨i,_,_,rfl⟩:=hp u (left_ne_zero_of_mul nz)
   obtain ⟨j,_,_,rfl⟩:=hq v (right_ne_zero_of_mul nz)
   rcases pair_uniq x y i j bf bq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·exact out (.inl ⟨rfl,rfl⟩)
   ·exact out (.inr ⟨rfl,rfl⟩)
 rw [coeff_mul,← Finset.sum_subset sub]
 ·have h12:(2:ℕ) ^ a+2 ^ b ≠ 2 ^ a+2 ^ c:=by
   have:=Nat.pow_lt_pow_right (by decide:1 < 2) hb;omega
  have h13:(2:ℕ) ^ a+2 ^ b ≠ 2 ^ b+2 ^ c:=by
   have:=Nat.pow_lt_pow_right (by decide:1 < 2) (ha.trans hb);omega
  have h23:(2:ℕ) ^ a+2 ^ c ≠ 2 ^ b+2 ^ c:=by
   have:=Nat.pow_lt_pow_right (by decide:1 < 2) ha;omega
  simp only [S,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   h12,h13,h23,false_and,or_self,not_false_eq_true,Finset.sum_singleton]
  rw [pair2 a b ha,pair2 a c (ha.trans hb),pair2 b c hb]
  ring
 ·rintro ⟨u,v⟩ mem out
  have bq:u+v=2 ^ a+2 ^ b+2 ^ c:=Finset.mem_antidiagonal.mp mem
  simp only [S,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
  by_contra nz
  obtain ⟨x,y,bf,hx,hy⟩:=factor (left_ne_zero_of_mul nz)
  obtain ⟨i,_,_,rfl⟩:=hp x hx
  obtain ⟨j,_,_,rfl⟩:=hq y hy
  obtain ⟨k,_,_,rfl⟩:=hr v (right_ne_zero_of_mul nz)
  have bB:2 ^ i+2 ^ j+2 ^ k=2 ^ a+2 ^ b+2 ^ c:=by omega
  rcases pow_uniq i j k bB with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ |
   ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  ·exact out (.inl ⟨by omega,rfl⟩)
  ·exact out (.inl ⟨by omega,rfl⟩)
  ·exact out (.inr (.inl ⟨by omega,rfl⟩))
  ·exact out (.inr (.inl ⟨by omega,rfl⟩))
  ·exact out (.inr (.inr ⟨by omega,rfl⟩))
  ·exact out (.inr (.inr ⟨by omega,rfl⟩))
private def m3 (xs1:List BF64) (sh1:ℕ) (xs2:List BF64) (sh2:ℕ)
  (xs3:List BF64) (sh3:ℕ) (a b c:ℕ):BF64:=
 (ab xs1 sh1 a*ab xs2 sh2 b+ab xs1 sh1 b*ab xs2 sh2 a)*ab xs3 sh3 c +
 (ab xs1 sh1 a*ab xs2 sh2 c+ab xs1 sh1 c*ab xs2 sh2 a)*ab xs3 sh3 b +
 (ab xs1 sh1 b*ab xs2 sh2 c+ab xs1 sh1 c*ab xs2 sh2 b)*ab xs3 sh3 a
private theorem ak (η : BF64 →+* F)
  (xs1:List BF64) (sh1 hi1:ℕ) (bo:xs1.length<=hi1+1)
  (xs2:List BF64) (sh2 hi2:ℕ) (bt:xs2.length<=hi2+1)
  (xs3:List BF64) (sh3 hi3:ℕ) (bq:xs3.length<=hi3+1)
  (bm:sh1<=2) (bl:sh2<=2) (bf:sh3<=2)
  {a b c:ℕ} (ha:a < b) (hb:b < c) :
  ((linear η xs1) ^ (2 ^ sh1)*(linear η xs2) ^ (2 ^ sh2)*(linear η xs3) ^ (2 ^ sh3)).coeff
   (2 ^ a+2 ^ b+2 ^ c) = η (m3 xs1 sh1 xs2 sh2 xs3 sh3 a b c):=by
 have supPow (xs:List BF64) (sh hi:ℕ) (hl:xs.length<=hi+1) (hsh:sh<=2) :
   a8 sh (hi+sh) ((linear η xs) ^ (2 ^ sh)):=by
  have base:=aq η xs hi hl
  interval_cases sh
  ·simpa using base
  ·simpa using ai base
  ·simpa using av base
 rw [aO (supPow xs1 sh1 hi1 bo bm) (supPow xs2 sh2 hi2 bt bl)
  (supPow xs3 sh3 hi3 bq bf) ha hb]
 simp only [uyz,m3,map_add,map_mul]
private def row5 (a b c:ℕ):List BF64:=
 [m3 low6 0 kEk 1 kEl 2 a b c,
  m3 low6 0 kEk 1 kEl 1 a b c,
  m3 low6 0 kEk 0 kEl 2 a b c,
  m3 low6 0 kEk 0 kEl 1 a b c,
  m3 low6 0 kEl 0 kEl 1 a b c]
private def mat5:List (List BF64):=
 [row5 5 6 7,row5 4 6 7,row5 4 5 7,row5 3 6 7,row5 3 5 7]
private def aF:List BF64:=
 [elt 0x266596656f0f99a8,elt 0x455645ac06f24623,elt 0x14c95e87bb30f239,elt 0x8db41abd0611e698,elt 0x2b77eccbfbbcd814]
private def aG:List BF64:=
 [elt 0x511d70efe2aed04b,elt 0x24a0b425c5f61882,elt 0x39281cb4d37b5972,elt 0xb242df15912b6aa9,elt 0xd9cc1c0b4f84befd]
private def aH:List BF64:=
 [elt 0x4325bf4d73dedf76,elt 0x1a657a76c30f0cc6,elt 0x4a37e61b925e7e17,elt 0x74ff8b705282e168,elt 0x30b1d67eaa323dbf]
private def al (v:List BF64):List BF64:=
 List.ofFn (fun j:Fin 5 =>
  ∑ i:Fin 5,YKN v i.val*YKN (mat5.getD i.val []) j.val)
private theorem aP:al aF=[1,0,0,0,0]:=by decide +kernel
private theorem aQ:al aG=[0,0,0,1,0]:=by decide +kernel
private theorem aR:al aH=[0,0,0,0,1]:=by decide +kernel
private theorem aC (η : BF64 →+* F) (x0 x1 x2 x3 x4:F)
    (h:∀ i:Fin 5,
      x0 * η (YKN (mat5.getD i.val []) 0) +
      x1 * η (YKN (mat5.getD i.val []) 1) +
      x2 * η (YKN (mat5.getD i.val []) 2) +
      x3 * η (YKN (mat5.getD i.val []) 3) +
      x4 * η (YKN (mat5.getD i.val []) 4)=0) :
    x0=0/\x3=0/\x4=0:=by
  have combine (v:List BF64) (b0 b1 b2 b3 b4:BF64)
      (hc:al v=[b0,b1,b2,b3,b4]) :
      x0 * η b0+x1 * η b1+x2 * η b2+x3 * η b3+x4 * η b4=0:=by
    have comb : ∑ i:Fin 5,η (YKN v i.val) *
        (x0 * η (YKN (mat5.getD i.val []) 0) +
         x1 * η (YKN (mat5.getD i.val []) 1) +
         x2 * η (YKN (mat5.getD i.val []) 2) +
         x3 * η (YKN (mat5.getD i.val []) 3) +
         x4 * η (YKN (mat5.getD i.val []) 4))=0:=by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i,mul_zero]
    have col (j:Fin 5) (bj:BF64) (hj:(al v).getD j.val 0=bj) :
        ∑ i:Fin 5,η (YKN v i.val) * η (YKN (mat5.getD i.val []) j.val) = η bj:=by
      rw [← hj]
      unfold al
      simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,
        Option.getD_some,map_sum,map_mul]
    have c0:=col 0 b0 (by rw [hc];rfl)
    have c1:=col 1 b1 (by rw [hc];rfl)
    have c2:=col 2 b2 (by rw [hc];rfl)
    have c3:=col 3 b3 (by rw [hc];rfl)
    have c4:=col 4 b4 (by rw [hc];rfl)
    rw [← c0,← c1,← c2,← c3,← c4]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Eq.trans ?_ comb
    apply Finset.sum_congr rfl
    intro i _
    change x0*(η (YKN v i.val) * η (YKN (mat5.getD i.val []) 0)) +
      x1*(η (YKN v i.val) * η (YKN (mat5.getD i.val []) 1)) +
      x2*(η (YKN v i.val) * η (YKN (mat5.getD i.val []) 2)) +
      x3*(η (YKN v i.val) * η (YKN (mat5.getD i.val []) 3)) +
      x4*(η (YKN v i.val) * η (YKN (mat5.getD i.val []) 4))=_
    ring
  refine ⟨?_,?_,?_⟩
  · have:=combine aF 1 0 0 0 0 aP;simpa using this
  · have:=combine aG 0 0 0 1 0 aQ;simpa using this
  · have:=combine aH 0 0 0 0 1 aR;simpa using this
private def a9:Fin 5-> ℕ
  | 0 => 224|1 => 208|2 => 176|3 => 200|4 => 168
private theorem aw :
  ∀ i:Fin 9,2 ^ i.val=256\/2 ^ i.val=128\/2 ^ i.val=64\/(1<=2 ^ i.val/\2 ^ i.val<=32):=by decide
private theorem aI :
  ∀ i:Fin 9,2 ^ i.val=256\/(1<=2 ^ i.val/\2 ^ i.val<=4)\/(8<=2 ^ i.val/\2 ^ i.val<=128/\8 ∣ 2 ^ i.val):=by decide
private theorem ao :
  ∀ r:Fin 5,168<=a9 r/\a9 r<=224/\(a9 r<=176\/200<=a9 r)/\8 ∣ a9 r:=by decide
private theorem aJ (i j:Fin 9) (ri:Fin 5) :
  let n:=(2 ^ i.val+2 ^ j.val) % 256
  n+6 < a9 ri\/a9 ri+5 < n:=by
 have hi:=aw i
 have hj:=aw j
 obtain ⟨lo,up,cut,_⟩:=ao ri
 dsimp only
 omega
private theorem aA (i j k:Fin 9) (ri:Fin 5)
  (lo:a9 ri<=(2 ^ i.val+2 ^ j.val+2 ^ k.val) % 256)
  (up:(2 ^ i.val+2 ^ j.val+2 ^ k.val) % 256<=a9 ri+5) :
  8<=2 ^ i.val/\2 ^ i.val<=128/\8 ∣ 2 ^ i.val:=by
 have gap:=aJ j k ri
 dsimp only at gap
 have low:=(ao ri).1
 rcases aI i with e|e|e
 ·omega
 ·omega
 ·exact e
private theorem aS (i:Fin 8) (j:Fin 9) (k:Fin 8) (ri:Fin 5) :
  let n:ℕ :=2 ^ i.val+2 ^ j.val+2 ^ k.val
  a9 ri<=n % 256->n % 256<=a9 ri+5->n=a9 ri:=by
 dsimp only
 intro lo up
 let a:Fin 9:=⟨i.val,by omega⟩
 let b:Fin 9:=⟨k.val,by omega⟩
 have h1:=aA a j b ri lo up
 have h2:=aA j a b ri (by dsimp [a,b];omega) (by dsimp [a,b];omega)
 have h3:=aA b j a ri (by dsimp [a,b];omega) (by dsimp [a,b];omega)
 dsimp [a,b] at h1 h2 h3
 have hw:=ao ri
 omega
private theorem aK (ri:Fin 5) (s:Fin 6)
  (i:Fin 8) (j:Fin 9) (k:Fin 8) (d:ℕ) (hd:d<=s.val)
  (he:(2 ^ i.val+2 ^ j.val+2 ^ k.val+d) % 256=a9 ri+s.val) :
  2 ^ i.val+2 ^ j.val+2 ^ k.val=a9 ri/\d=s.val:=by
 have hn:=aS i j k ri
 dsimp only at hn
 have h:=hn (by omega) (by omega)
 exact ⟨h,by omega⟩
private theorem aT :
  ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 9,∀ d:Fin 9,
   (2 ^ i.val+d.val) % 256 ≠ a9 ri+s.val:=by
 intro ri s i d he
 have hcap:=aw i
 have hlow:=(ao ri).1
 omega
private theorem aU :
  ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 9,∀ j:Fin 9,∀ d:Fin 7,
   (2 ^ i.val+2 ^ j.val+d.val) % 256 ≠ a9 ri+s.val:=by
 intro ri s i j d he
 have h:=aJ i j ri
 have hlow:=(ao ri).1
 dsimp only at h
 omega
private theorem aB :
  ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 8,∀ j:Fin 9,∀ k:Fin 8,∀ d:Fin 5,
   d.val<=2*(s.val / 2) →
   (2 ^ i.val+2 ^ j.val+2 ^ k.val+d.val) % 256=a9 ri+s.val →
   2 ^ i.val+2 ^ j.val+2 ^ k.val=a9 ri/\d.val=s.val:=by
 intro ri s i j k d hd he
 exact aK ri s i j k d.val (by omega) he
private theorem aV :
  ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 8,∀ j:Fin 6,∀ k:Fin 7,∀ d:Fin 6,
   d.val<=s.val →
   (2 ^ i.val+2 ^ j.val+2 ^ k.val+d.val) % 256=a9 ri+s.val →
   2 ^ i.val+2 ^ j.val+2 ^ k.val=a9 ri/\d.val=s.val:=by
 intro ri s i j k d hd he
 exact aK ri s i ⟨j.val,by omega⟩ ⟨k.val,by omega⟩ d.val hd he
private def row6 (k:ℕ):List BF64:=
 [ab kEl 2 k,ab kEk 1 k,ab kEk 0 k,ab low6 0 k,ab kEl 1 k,ab kEl 0 k]
private def mat56:List (List BF64):=
 [row6 7,row6 6,row6 5,row6 4,row6 3]
private def invA5:List (List BF64):=
 [[elt 0x9faa07cd627c8c00,elt 0xf057793ce95d6bdd,elt 0x6e9668fa9e1dcf00,elt 0x6982bc0de2f58cd3,elt 0xcfc1ce6420e02158],
  [elt 0xa1d0efb1daab1815,elt 0x2ba8a32d31d72792,elt 0xe966c46ecb5687e3,elt 0x91068fb16d7241f0,elt 0x78fd9fb319005c17],
  [elt 0xdedbfa1f01f4909d,elt 0xb8c845a402e5b63b,elt 0xacfbb525eb6755a3,elt 0x8cd1aafe68402a51,elt 0x61d366a37c6af237],
  [elt 0x80c05cff2eb4c2b4,elt 0x150064da3e90cf8d,elt 0x88bfaa591dea7e6f,elt 0x8137dc4191966fd8,elt 0xef973e8f5206066a],
  [elt 0xedbef76652116d9b,elt 0x78c395f3e05256d,elt 0xef785853979de97f,elt 0xb2dc66eae6f61d4f,elt 0x8c36ca1c67c4f4f4]]
private def a7:List BF64:=
 [elt 0xed5f8a49229fd8e9,elt 0xdb2abcdea453a25,elt 0xf0ff17ebb1d9ad4f,
  elt 0x1dcfbc65d032c076,elt 0x3a387d9d9d4c4a3b]
private def ap (v:List BF64):List BF64:=
 List.ofFn (fun j:Fin 6 =>
  ∑ i:Fin 5,YKN v i.val*YKN (mat56.getD i.val []) j.val)
private theorem aW:ap (invA5.getD 0 [])=[1,0,0,0,0,YKN a7 0]:=by decide +kernel
private theorem aX:ap (invA5.getD 1 [])=[0,1,0,0,0,YKN a7 1]:=by decide +kernel
private theorem aY:ap (invA5.getD 2 [])=[0,0,1,0,0,YKN a7 2]:=by decide +kernel
private theorem aZ:ap (invA5.getD 3 [])=[0,0,0,1,0,YKN a7 3]:=by decide +kernel
private theorem a_:ap (invA5.getD 4 [])=[0,0,0,0,1,YKN a7 4]:=by decide +kernel
private theorem b7 :
  YKN a7 1*YKN a7 4 ^ 2*YKN a7 2 ^ 4 +
  YKN a7 1 ^ 3*1 ^ 4 +
  YKN a7 0*YKN a7 2 ^ 6 ≠ 0:=by decide +kernel
private theorem b9 :
  ab kEk 0 7*ab low6 0 6+ab kEk 0 6*ab low6 0 7 ≠ 0:=by decide +kernel
private theorem ba (η : BF64 →+* F) (q0 q1 q2 q3 q4 q5:F)
  (h:∀ i:Fin 5,
   q0 * η (YKN (mat56.getD i.val []) 0) +
   q1 * η (YKN (mat56.getD i.val []) 1) +
   q2 * η (YKN (mat56.getD i.val []) 2) +
   q3 * η (YKN (mat56.getD i.val []) 3) +
   q4 * η (YKN (mat56.getD i.val []) 4) +
   q5 * η (YKN (mat56.getD i.val []) 5)=0)
  (syz:q1*q4 ^ 2*q2 ^ 4+q1 ^ 3*q5 ^ 4+q0*q2 ^ 6=0) :
  q0=0/\q1=0/\q2=0/\q3=0/\q4=0/\q5=0:=by
 have combine (v:List BF64) (b0 b1 b2 b3 b4 b5:BF64)
   (hc:ap v=[b0,b1,b2,b3,b4,b5]) :
   q0 * η b0+q1 * η b1+q2 * η b2+q3 * η b3+q4 * η b4+q5 * η b5=0:=by
  have comb : ∑ i:Fin 5,η (YKN v i.val) *
    (q0 * η (YKN (mat56.getD i.val []) 0) +
     q1 * η (YKN (mat56.getD i.val []) 1) +
     q2 * η (YKN (mat56.getD i.val []) 2) +
     q3 * η (YKN (mat56.getD i.val []) 3) +
     q4 * η (YKN (mat56.getD i.val []) 4) +
     q5 * η (YKN (mat56.getD i.val []) 5))=0:=by
   apply Finset.sum_eq_zero
   intro i _
   rw [h i,mul_zero]
  have col (j:Fin 6) (bj:BF64) (hj:(ap v).getD j.val 0=bj) :
    ∑ i:Fin 5,η (YKN v i.val) * η (YKN (mat56.getD i.val []) j.val) = η bj:=by
   rw [← hj]
   unfold ap
   simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,
    Option.getD_some,map_sum,map_mul]
  have c0:=col 0 b0 (by rw [hc];rfl)
  have c1:=col 1 b1 (by rw [hc];rfl)
  have c2:=col 2 b2 (by rw [hc];rfl)
  have c3:=col 3 b3 (by rw [hc];rfl)
  have c4:=col 4 b4 (by rw [hc];rfl)
  have c5:=col 5 b5 (by rw [hc];rfl)
  rw [← c0,← c1,← c2,← c3,← c4,← c5]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
   ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
   ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Eq.trans ?_ comb
  apply Finset.sum_congr rfl
  intro i _
  change q0*(η (YKN v i.val) * η (YKN (mat56.getD i.val []) 0)) +
   q1*(η (YKN v i.val) * η (YKN (mat56.getD i.val []) 1)) +
   q2*(η (YKN v i.val) * η (YKN (mat56.getD i.val []) 2)) +
   q3*(η (YKN v i.val) * η (YKN (mat56.getD i.val []) 3)) +
   q4*(η (YKN v i.val) * η (YKN (mat56.getD i.val []) 4)) +
   q5*(η (YKN v i.val) * η (YKN (mat56.getD i.val []) 5))=_
  ring
 have e0:q0 = η (YKN a7 0)*q5:=by
  have:=combine (invA5.getD 0 []) 1 0 0 0 0 (YKN a7 0) aW
  simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
  linear_combination this - (η (YKN a7 0)*q5)*CharTwo.two_eq_zero (R:=F)
 have e1:q1 = η (YKN a7 1)*q5:=by
  have:=combine (invA5.getD 1 []) 0 1 0 0 0 (YKN a7 1) aX
  simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
  linear_combination this - (η (YKN a7 1)*q5)*CharTwo.two_eq_zero (R:=F)
 have e2:q2 = η (YKN a7 2)*q5:=by
  have:=combine (invA5.getD 2 []) 0 0 1 0 0 (YKN a7 2) aY
  simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
  linear_combination this - (η (YKN a7 2)*q5)*CharTwo.two_eq_zero (R:=F)
 have e3:q3 = η (YKN a7 3)*q5:=by
  have:=combine (invA5.getD 3 []) 0 0 0 1 0 (YKN a7 3) aZ
  simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
  linear_combination this - (η (YKN a7 3)*q5)*CharTwo.two_eq_zero (R:=F)
 have e4:q4 = η (YKN a7 4)*q5:=by
  have:=combine (invA5.getD 4 []) 0 0 0 0 1 (YKN a7 4) a_
  simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
  linear_combination this - (η (YKN a7 4)*q5)*CharTwo.two_eq_zero (R:=F)
 rw [e0,e1,e2,e4] at syz
 have fac:q5 ^ 7 * η (YKN a7 1*YKN a7 4 ^ 2*YKN a7 2 ^ 4 +
   YKN a7 1 ^ 3*1 ^ 4+YKN a7 0*YKN a7 2 ^ 6)=0:=by
  simp only [map_add,map_mul,map_pow,map_one]
  linear_combination syz
 have bf : η (YKN a7 1*YKN a7 4 ^ 2*YKN a7 2 ^ 4 +
   YKN a7 1 ^ 3*1 ^ 4+YKN a7 0*YKN a7 2 ^ 6) ≠ 0:=
  (map_ne_zero η).mpr b7
 have hq5:q5=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp fac).resolve_right bf)
 simp [e0,e1,e2,e3,e4,hq5]
private def aj:Fin 5-> ℕ
  | 0 => 128|1 => 64|2 => 32|3 => 16|4 => 8
private theorem be :
  ∀ ri:Fin 5,∀ d:Fin 3,∀ i:Fin 9,∀ j:Fin 5,
   j.val<=2*d.val →
   (2 ^ i.val+j.val) % 256=aj ri+2*d.val →
   2 ^ i.val=aj ri/\j.val=2*d.val:=by
 have dense:∀ r:Fin 5,8<=aj r/\8 ∣ aj r:=by decide
 intro ri d i j hj he
 obtain ⟨low,div⟩:=dense ri
 have hi:=aI i
 omega
theorem kEn (η : BF64 →+* F)
    {a2 a1 c0 b2 b1 d0:F[X]}
    (bJ:a2.natDegree<=2) (ch:a1.natDegree<=2) (dc0:c0.natDegree<=3)
    (db2:b2.natDegree<=3) (db1:b1.natDegree<=3) (dd0:d0.natDegree<=4)
    (dJ:a2 ≠ 0\/a1 ≠ 0)
    (rel:let h:=linear η kEl;let y:=linear η kEk;let l:=linear η low6
      let E:=a2*h ^ 2+a1*h+c0
      let P:=b2*h ^ 2+b1*h+d0
      (b2 ^ 256+l*a2 ^ 256)*(P+y*E) ^ 2 +
      (b1 ^ 256+l*a1 ^ 256)*E * (P+y*E) +
      (d0 ^ 256+l*c0 ^ 256)*E ^ 2=0):False:=by
  let h:=linear η kEl
  let y:=linear η kEk
  let l:=linear η low6
  let E:=a2*h ^ 2+a1*h+c0
  let P:=b2*h ^ 2+b1*h+d0
  have bI:a8 0 5 h:=aq η kEl 5 (by decide)
  have bq:a8 1 6 (h ^ 2):=ai bI
  have bm:a8 2 7 (h ^ 4):=av bI
  have bB:a8 0 7 y:=aq η kEk 7 (by decide)
  have bA:a8 1 8 (y ^ 2):=ai bB
  have bf:a8 0 7 l:=aq η low6 7 (by decide)
  have cN:(2:F[X])=0:=CharTwo.two_eq_zero
  have miss1 {u v P0:F[X]} {lo hi q s D:ℕ} (ri:Fin 5) (hs:s<=5) (hD:D<=8)
      (hhi:hi<=8) (dv:v.natDegree<=D) (hP:a8 lo hi P0) :
      (u ^ 256*v * P0).coeff (256*q+(a9 ri+s))=0:=by
    apply am dv (by fin_cases ri <;> simp [a9] <;> omega)
    intro e d hd he
    obtain ⟨k,_,hkh,rfl⟩:=hP e he
    exact aT ri ⟨s,by omega⟩ ⟨k,by omega⟩ ⟨d,by omega⟩
  have miss2 {u v P1 P2:F[X]} {lo1 hi1 lo2 hi2 q s D:ℕ} (ri:Fin 5) (hs:s<=5) (hD:D<=6)
      (h1:hi1<=8) (h2:hi2<=8) (dv:v.natDegree<=D)
      (bZ:a8 lo1 hi1 P1) (c9:a8 lo2 hi2 P2) :
      (u ^ 256*v * (P1*P2)).coeff (256*q+(a9 ri+s))=0:=by
    apply am dv (by fin_cases ri <;> simp [a9] <;> omega)
    intro e d hd he
    obtain ⟨e1,e2,cT,dD,dF⟩:=factor he
    obtain ⟨k1,_,cm,rfl⟩:=bZ e1 dD
    obtain ⟨k2,_,cj,rfl⟩:=c9 e2 dF
    rw [← cT]
    exact aU ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨d,by omega⟩
  have expEq :
      a2 ^ 256*a2 ^ 2*(l*y ^ 2*h ^ 4) +
      a2 ^ 256*a1 ^ 2*(l*y ^ 2*h ^ 2) +
      a1 ^ 256*a2 ^ 2*(l*y * h ^ 4) +
      a1 ^ 256*a1 ^ 2*(l*y * h ^ 2) +
      a1 ^ 256*(a2*b1+a1*b2)*(l*h * h ^ 2) +
      (a2 ^ 256*c0 ^ 2*(l*y ^ 2) +
       a2 ^ 256*b2 ^ 2*(l*h ^ 4) +
       a2 ^ 256*b1 ^ 2*(l*h ^ 2) +
       a2 ^ 256*d0 ^ 2*l +
       b2 ^ 256*a2 ^ 2*(y ^ 2*h ^ 4) +
       b2 ^ 256*a1 ^ 2*(y ^ 2*h ^ 2) +
       b2 ^ 256*c0 ^ 2*y ^ 2 +
       b2 ^ 256*b2 ^ 2*h ^ 4 +
       b2 ^ 256*b1 ^ 2*h ^ 2 +
       b2 ^ 256*d0 ^ 2 +
       a1 ^ 256*c0 ^ 2*(l*y) +
       a1 ^ 256*(a2*b2)*(l*h ^ 4) +
       a1 ^ 256*(a2*d0+a1*b1+c0*b2)*(l*h ^ 2) +
       a1 ^ 256*(a1*d0+c0*b1)*(l*h) +
       a1 ^ 256*(c0*d0)*l +
       b1 ^ 256*a2 ^ 2*(y*h ^ 4) +
       b1 ^ 256*a1 ^ 2*(y*h ^ 2) +
       b1 ^ 256*c0 ^ 2*y +
       b1 ^ 256*(a2*b2)*h ^ 4 +
       b1 ^ 256*(a2*b1+a1*b2)*(h*h ^ 2) +
       b1 ^ 256*(a2*d0+a1*b1+c0*b2)*h ^ 2 +
       b1 ^ 256*(a1*d0+c0*b1)*h +
       b1 ^ 256*(c0*d0) +
       c0 ^ 256*a2 ^ 2*(l*h ^ 4) +
       c0 ^ 256*a1 ^ 2*(l*h ^ 2) +
       c0 ^ 256*c0 ^ 2*l +
       d0 ^ 256*a2 ^ 2*h ^ 4 +
       d0 ^ 256*a1 ^ 2*h ^ 2 +
       d0 ^ 256*c0 ^ 2)=0:=by
    have dj:(P+y*E) ^ 2=P ^ 2+y ^ 2*E ^ 2:=by
      linear_combination (P*y * E)*cN
    have cZ:E ^ 2=a2 ^ 2*h ^ 4+a1 ^ 2*h ^ 2+c0 ^ 2:=by
      unfold E
      linear_combination (a2*a1*h ^ 3+a2*c0*h ^ 2+a1*c0*h)*cN
    have dA:P ^ 2=b2 ^ 2*h ^ 4+b1 ^ 2*h ^ 2+d0 ^ 2:=by
      unfold P
      linear_combination (b2*b1*h ^ 3+b2*d0*h ^ 2+b1*d0*h)*cN
    change (b2 ^ 256+l*a2 ^ 256)*(P+y*E) ^ 2 +
      (b1 ^ 256+l*a1 ^ 256)*E * (P+y*E) +
      (d0 ^ 256+l*c0 ^ 256)*E ^ 2=0 at rel
    have dB:(b1 ^ 256+l*a1 ^ 256)*E * (P+y*E) =
        (b1 ^ 256+l*a1 ^ 256)*E * P+(b1 ^ 256+l*a1 ^ 256)*y * E ^ 2:=by ring
    rw [dj,dB,cZ,dA] at rel
    unfold E P at rel
    linear_combination rel
  have bo:(a2 ^ 2).natDegree<=4:=by rw [natDegree_pow];omega
  have bD:(a1 ^ 2).natDegree<=4:=by rw [natDegree_pow];omega
  have bl:(c0 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have bH:(b2 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have bE:(b1 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have bC:(d0 ^ 2).natDegree<=8:=by rw [natDegree_pow];omega
  have bW:(a2*b2).natDegree<=5:=natDegree_mul_le.trans (by omega)
  have bt:(a2*b1+a1*b2).natDegree<=5:=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dmid:(a2*d0+a1*b1+c0*b2).natDegree<=6:=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))
  have dlow:(a1*d0+c0*b1).natDegree<=6:=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have dcd:(c0*d0).natDegree<=7:=natDegree_mul_le.trans (by omega)
  have step (s:ℕ) (hs:s<=5) (bL:a2.natDegree<=s / 2) (bK:a1.natDegree<=s / 2)
      (h5:(a2*b1+a1*b2).natDegree<=s) (q:ℕ) :
      a2.coeff q ^ 256*(a2 ^ 2).coeff s=0/\
      a1.coeff q ^ 256*(a1 ^ 2).coeff s=0/\
      a1.coeff q ^ 256*(a2*b1+a1*b2).coeff s=0:=by
    have bO:(a2 ^ 2).natDegree<=2*(s / 2):=by rw [natDegree_pow];omega
    have bV:(a1 ^ 2).natDegree<=2*(s / 2):=by rw [natDegree_pow];omega
    have hsys (ri:Fin 5) :
        (a2.coeff q ^ 256*(a2 ^ 2).coeff s) * η (YKN (mat5.getD ri.val []) 0) +
        (a2.coeff q ^ 256*(a1 ^ 2).coeff s) * η (YKN (mat5.getD ri.val []) 1) +
        (a1.coeff q ^ 256*(a2 ^ 2).coeff s) * η (YKN (mat5.getD ri.val []) 2) +
        (a1.coeff q ^ 256*(a1 ^ 2).coeff s) * η (YKN (mat5.getD ri.val []) 3) +
        (a1.coeff q ^ 256*(a2*b1+a1*b2).coeff s) * η (YKN (mat5.getD ri.val []) 4)=0:=by
      have hz:=congrArg (fun f:F[X] => f.coeff (256*q+(a9 ri+s))) expEq
      rw [coeff_zero] at hz
      have bx:a9 ri+s < 256:=by fin_cases ri <;> simp [a9] <;> omega
      have sigEven {u v P1 P2 P3:F[X]} {lo1 hi1 lo2 hi2 lo3 hi3:ℕ}
          (dv:v.natDegree<=2*(s / 2))
          (h1:hi1<=7) (h2:hi2<=8) (h3:hi3<=7)
          (bZ:a8 lo1 hi1 P1) (c9:a8 lo2 hi2 P2) (dp:a8 lo3 hi3 P3) :
          (u ^ 256*v * (P1*P2*P3)).coeff (256*q+(a9 ri+s)) =
            u.coeff q ^ 256*v.coeff s*(P1*P2*P3).coeff (a9 ri):=by
        by_cases ci:s<=2*(s / 2)
        · exact uwf dv ci bx (by
            intro e d hd he hmod
            obtain ⟨cF,e3,bu,h12,h3⟩:=factor he
            obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12
            obtain ⟨k1,_,cm,rfl⟩:=bZ e1 h1
            obtain ⟨k2,_,cj,rfl⟩:=c9 e2 h2
            obtain ⟨k3,_,cQ,rfl⟩:=dp e3 h3
            rw [← bu,← h12'] at hmod ⊢
            exact aB ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd hmod)
        · have dK:v.coeff s=0:=coeff_eq_zero_of_natDegree_lt (by omega)
          rw [dK,mul_zero,zero_mul]
          apply am dv bx
          intro e d hd he hmod
          obtain ⟨cF,e3,bu,h12,h3⟩:=factor he
          obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12
          obtain ⟨k1,_,cm,rfl⟩:=bZ e1 h1
          obtain ⟨k2,_,cj,rfl⟩:=c9 e2 h2
          obtain ⟨k3,_,cQ,rfl⟩:=dp e3 h3
          rw [← bu,← h12'] at hmod
          have cH:=(aB ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd hmod).2
          dsimp only at cH
          omega
      have s0:=sigEven (u:=a2) (v:=a2 ^ 2) bO le_rfl le_rfl le_rfl bf bA bm
      have s1:=sigEven (u:=a2) (v:=a1 ^ 2) bV le_rfl le_rfl (by decide) bf bA bq
      have s2:=sigEven (u:=a1) (v:=a2 ^ 2) bO le_rfl (by decide) le_rfl bf bB bm
      have s3:=sigEven (u:=a1) (v:=a1 ^ 2) bV le_rfl (by decide) (by decide) bf bB bq
      have s4:=uwf (u:=a1) (v:=a2*b1+a1*b2) (P:=l*h * h ^ 2)
        (q:=q) (r:=a9 ri) (s:=s) (D:=s) h5 le_rfl bx (by
          intro e d hd he hmod
          obtain ⟨cF,e3,bu,h12,h3⟩:=factor he
          obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12
          obtain ⟨k1,_,cm,rfl⟩:=bf e1 h1
          obtain ⟨k2,_,cj,rfl⟩:=bI e2 h2
          obtain ⟨k3,_,cQ,rfl⟩:=bq e3 h3
          rw [← bu,← h12'] at hmod ⊢
          exact aV ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd hmod)
      have cO:(b2 ^ 256*d0 ^ 2).coeff (256*q+(a9 ri+s))=0:=
        uxx bC bx (by fin_cases ri <;> simp [a9] <;> omega)
      have cy:(b1 ^ 256*(c0*d0)).coeff (256*q+(a9 ri+s))=0:=
        uxx dcd bx (by fin_cases ri <;> simp [a9] <;> omega)
      have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*q+(a9 ri+s))=0:=
        uxx bl bx (by fin_cases ri <;> simp [a9] <;> omega)
      simp only [coeff_add,s0,s1,s2,s3,s4,cO,cy,bg2,
        miss2 ri hs (by decide) (by decide) (by decide) bl bf bA,
        miss2 ri hs (by decide) (by decide) (by decide) bH bf bm,
        miss2 ri hs (by decide) (by decide) (by decide) bE bf bq,
        miss1 ri hs (by decide) (by decide) bC bf,
        miss2 ri hs (by decide) (by decide) (by decide) bo bA bm,
        miss2 ri hs (by decide) (by decide) (by decide) bD bA bq,
        miss1 ri hs (by decide) (by decide) bl bA,
        miss1 ri hs (by decide) (by decide) bH bm,
        miss1 ri hs (by decide) (by decide) bE bq,
        miss2 ri hs (by decide) (by decide) (by decide) bl bf bB,
        miss2 ri hs (by decide) (by decide) (by decide) bW bf bm,
        miss2 ri hs (by decide) (by decide) (by decide) dmid bf bq,
        miss2 ri hs (by decide) (by decide) (by decide) dlow bf bI,
        miss1 ri hs (by decide) (by decide) dcd bf,
        miss2 ri hs (by decide) (by decide) (by decide) bo bB bm,
        miss2 ri hs (by decide) (by decide) (by decide) bD bB bq,
        miss1 ri hs (by decide) (by decide) bl bB,
        miss1 ri hs (by decide) (by decide) bW bm,
        miss2 ri hs (by decide) (by decide) (by decide) bt bI bq,
        miss1 ri hs (by decide) (by decide) dmid bq,
        miss1 ri hs (by decide) (by decide) dlow bI,
        miss2 ri hs (by decide) (by decide) (by decide) bo bf bm,
        miss2 ri hs (by decide) (by decide) (by decide) bD bf bq,
        miss1 ri hs (by decide) (by decide) bl bf,
        miss1 ri hs (by decide) (by decide) bo bm,
        miss1 ri hs (by decide) (by decide) bD bq,
        add_zero] at hz
      have evalC (a b c:ℕ) (ha:a < b) (hb:b < c) (hr:a9 ri=2 ^ a+2 ^ b+2 ^ c) :
          (l*y ^ 2*h ^ 4).coeff (a9 ri) = η (m3 low6 0 kEk 1 kEl 2 a b c)/\
          (l*y ^ 2*h ^ 2).coeff (a9 ri) = η (m3 low6 0 kEk 1 kEl 1 a b c)/\
          (l*y * h ^ 4).coeff (a9 ri) = η (m3 low6 0 kEk 0 kEl 2 a b c)/\
          (l*y * h ^ 2).coeff (a9 ri) = η (m3 low6 0 kEk 0 kEl 1 a b c)/\
          (l*h * h ^ 2).coeff (a9 ri) = η (m3 low6 0 kEl 0 kEl 1 a b c):=by
        rw [hr]
        refine ⟨?_,?_,?_,?_,?_⟩
        · simpa [l,y,h] using ak η low6 0 7 (by decide) kEk 1 7 (by decide) kEl 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · simpa [l,y,h] using ak η low6 0 7 (by decide) kEk 1 7 (by decide) kEl 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · simpa [l,y,h] using ak η low6 0 7 (by decide) kEk 0 7 (by decide) kEl 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · simpa [l,y,h] using ak η low6 0 7 (by decide) kEk 0 7 (by decide) kEl 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        · simpa [l,h] using ak η low6 0 7 (by decide) kEl 0 5 (by decide) kEl 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
      fin_cases ri
      · obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 5 6 7 (by decide) (by decide) (by decide)
        simp only [mat5,row5,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      · obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 4 6 7 (by decide) (by decide) (by decide)
        simp only [mat5,row5,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      · obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 4 5 7 (by decide) (by decide) (by decide)
        simp only [mat5,row5,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      · obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 3 6 7 (by decide) (by decide) (by decide)
        simp only [mat5,row5,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      · obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 3 5 7 (by decide) (by decide) (by decide)
        simp only [mat5,row5,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
    exact aC η _ _ _ _ _ hsys
  have sq_top (u:F[X]) (d:ℕ) (_hd:u.natDegree<=d):(u ^ 2).coeff (2*d)=u.coeff d ^ 2:=by
    have eq:u = ∑ n ∈ u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
    conv_lhs => rw [eq]
    rw [show (2:ℕ)=2 ^ 1 by decide,sum_pow_char_pow,finsetSum_coeff]
    by_cases hm:d ∈ u.support
    · rw [Finset.sum_eq_single d]
      · simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm d (2 ^ 1))]
      · intro b _ hb
        simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2 ^ 1 ≠ 2 ^ 1*d by omega)]
      · intro h';exact absurd hm h'
    · rw [Finset.sum_eq_zero]
      · have hz:u.coeff d=0:=notMem_support_iff.mp hm
        rw [hz,zero_pow (by decide:(2:ℕ) ^ 1 ≠ 0)]
      · intro b hb
        have dI:b*2 ^ 1 ≠ 2 ^ 1*d:=fun heq => hm ((show b=d by omega) ▸ hb)
        simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg dI]
  have deg_drop (u:F[X]) (d:ℕ) (hd:u.natDegree<=d+1) (hz:u.coeff (d+1)=0) :
      u.natDegree<=d:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he:n=d+1
    · rw [he,hz]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have kill_even (s:ℕ) (hs:s<=5) (bL:a2.natDegree<=s / 2) (bK:a1.natDegree<=s / 2)
      (h5:(a2*b1+a1*b2).natDegree<=s) (ci:2*(s / 2)=s) :
      a2.coeff (s / 2)=0/\a1.coeff (s / 2)=0:=by
    constructor
    · have h:=(step s hs bL bK h5 (s / 2)).1
      have hsq:=sq_top a2 (s / 2) bL
      rw [ci] at hsq
      rw [hsq,← pow_add] at h
      exact eq_zero_of_pow_eq_zero h
    · have h:=(step s hs bL bK h5 (s / 2)).2.1
      have hsq:=sq_top a1 (s / 2) bK
      rw [ci] at hsq
      rw [hsq,← pow_add] at h
      exact eq_zero_of_pow_eq_zero h
  by_cases ha1z:a1=0
  ·
    subst ha1z
    have cP:a2 ≠ 0:=dJ.resolve_right (not_not.mpr rfl)
    have kill_a2 (d:ℕ) (hd:d<=2) (hdeg:a2.natDegree<=d):a2.coeff d=0:=by
      have hz:=congrArg (fun f:F[X] => f.coeff (256*d+(a9 0+2*d))) expEq
      rw [coeff_zero] at hz
      have bx:a9 0+2*d < 256:=by simp [a9];omega
      have di:(a2 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
      have s0:=uwf (u:=a2) (v:=a2 ^ 2) (P:=l*y ^ 2*h ^ 4)
        (q:=d) (r:=a9 0) (s:=2*d) (D:=2*d) di le_rfl bx (by
          intro e j hj he hmod
          obtain ⟨cF,e3,bu,h12,h3⟩:=factor he
          obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12
          obtain ⟨k1,_,cm,rfl⟩:=bf e1 h1
          obtain ⟨k2,_,cj,rfl⟩:=bA e2 h2
          obtain ⟨k3,_,cQ,rfl⟩:=bm e3 h3
          rw [← bu,← h12'] at hmod ⊢
          exact aB 0 ⟨2*d,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨j,by omega⟩ (by dsimp;omega) hmod)
      have cO:(b2 ^ 256*d0 ^ 2).coeff (256*d+(a9 0+2*d))=0:=
        uxx bC bx (by simp [a9];omega)
      have cy:(b1 ^ 256*(c0*d0)).coeff (256*d+(a9 0+2*d))=0:=
        uxx dcd bx (by simp [a9];omega)
      have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*d+(a9 0+2*d))=0:=
        uxx bl bx (by simp [a9];omega)
      have bN:(a2*b1).natDegree<=5:=by simpa only [zero_mul,add_zero] using bt
      have cq:(a2*d0+c0*b2).natDegree<=6:=by simpa only [zero_mul,add_zero] using dmid
      have cg:(c0*b1).natDegree<=6:=by simpa only [zero_mul,zero_add] using dlow
      simp only [zero_pow (by decide:(256:ℕ) ≠ 0),zero_pow (by decide:(2:ℕ) ≠ 0),
        zero_mul,mul_zero,zero_add,add_zero,coeff_add,s0,cO,cy,bg2,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) bl bf bA,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) bH bf bm,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) bE bf bq,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bC bf,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) bo bA bm,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bl bA,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bH bm,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bE bq,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) bo bB bm,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bl bB,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bW bm,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) bN bI bq,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) cq bq,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) cg bI,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) bo bf bm,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bl bf,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) bo bm] at hz
      have cB:(l*y ^ 2*h ^ 4).coeff (a9 0) ≠ 0:=by
        rw [show a9 0=2 ^ 5+2 ^ 6+2 ^ 7 by decide]
        have:=ak η low6 0 7 (by decide) kEk 1 7 (by decide) kEl 2 5 (by decide) (by decide) (by decide) (by decide) (by decide:5 < 6) (by decide:6 < 7)
        rw [show l*y ^ 2*h ^ 4=(linear η low6) ^ (2 ^ 0)*(linear η kEk) ^ (2 ^ 1)*(linear η kEl) ^ (2 ^ 2) by simp [l,y,h],this]
        exact (map_ne_zero η).mpr (by decide +kernel)
      have hsq:a2.coeff d ^ 256*(a2 ^ 2).coeff (2*d)=0:=(mul_eq_zero.mp hz).resolve_right cB
      rw [sq_top a2 d hdeg,← pow_add] at hsq
      exact eq_zero_of_pow_eq_zero hsq
    have h2:a2.coeff 2=0:=kill_a2 2 (by decide) bJ
    have d1:a2.natDegree<=1:=deg_drop a2 1 bJ h2
    have h1:a2.coeff 1=0:=kill_a2 1 (by decide) d1
    have d0' : a2.natDegree<=0:=deg_drop a2 0 d1 h1
    have h0:a2.coeff 0=0:=kill_a2 0 (by decide) d0'
    apply cP
    ext n
    rcases n with _|_ | _|n
    · exact h0
    · exact h1
    · exact h2
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have kill_d5 (s:ℕ) (hs:s<=5) (bL:a2.natDegree<=s / 2) (bK:a1.natDegree<=s / 2)
      (h5:(a2*b1+a1*b2).natDegree<=s):(a2*b1+a1*b2).coeff s=0:=by
    have h:=(step s hs bL bK h5 a1.natDegree).2.2
    have dH:a1.coeff a1.natDegree ^ 256 ≠ 0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha1z)
    exact (mul_eq_zero.mp h).resolve_left dH
  have k5:=kill_d5 5 (by decide) bJ ch bt
  have bP:(a2*b1+a1*b2).natDegree<=4:=deg_drop _ 4 bt k5
  obtain ⟨cU,cv⟩:=kill_even 4 (by decide) bJ ch bP rfl
  have k4:=kill_d5 4 (by decide) bJ ch bP
  have bG:a2.natDegree<=1:=deg_drop a2 1 bJ cU
  have bF:a1.natDegree<=1:=deg_drop a1 1 ch cv
  have cx:(a2*b1+a1*b2).natDegree<=3:=deg_drop _ 3 bP k4
  have k3:=kill_d5 3 (by decide) bG bF cx
  have bQ:(a2*b1+a1*b2).natDegree<=2:=deg_drop _ 2 cx k3
  obtain ⟨dC,cw⟩:=kill_even 2 (by decide) bG bF bQ rfl
  have k2:=kill_d5 2 (by decide) bG bF bQ
  have bM:a2.natDegree<=0:=deg_drop a2 0 bG dC
  have bY:a1.natDegree<=0:=deg_drop a1 0 bF cw
  have cs:(a2*b1+a1*b2).natDegree<=1:=deg_drop _ 1 bQ k2
  have k1:=kill_d5 1 (by decide) bM bY cs
  have bN:(a2*b1+a1*b2).natDegree<=0:=deg_drop _ 0 cs k1
  obtain ⟨_,cW⟩:=kill_even 0 (by decide) bM bY bN rfl
  apply ha1z
  ext n
  rcases n with _|_ | _|n
  · exact cW
  · exact cw
  · exact cv
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
theorem kEo (η : BF64 →+* F)
    {c0 b2 b1 d0:F[X]}
    (bm:c0.natDegree<=2) (cv:b2.natDegree<=2) (bZ:b1.natDegree<=2) (dd0:d0.natDegree<=3)
    (cj:c0 ≠ 0)
    (rel:let h:=linear η kEl;let y:=linear η kEk;let l:=linear η low6
      let P:=b2*h ^ 2+b1*h+d0
      b2 ^ 256*(P+y*c0) ^ 2 +
      b1 ^ 256*c0*(P+y*c0) +
      (d0 ^ 256+l*c0 ^ 256)*c0 ^ 2=0):False:=by
  let h:=linear η kEl
  let y:=linear η kEk
  let l:=linear η low6
  let P:=b2*h ^ 2+b1*h+d0
  have bx:a8 0 5 h:=aq η kEl 5 (by decide)
  have cm:a8 1 6 (h ^ 2):=ai bx
  have cW:a8 2 7 (h ^ 4):=av bx
  have bF:a8 0 7 y:=aq η kEk 7 (by decide)
  have cT:a8 1 8 (y ^ 2):=ai bF
  have bL:a8 0 7 l:=aq η low6 7 (by decide)
  have cH:(2:F[X])=0:=CharTwo.two_eq_zero
  have expEq :
      b2 ^ 256*b2 ^ 2*h ^ 4 +
      b2 ^ 256*c0 ^ 2*y ^ 2 +
      b1 ^ 256*c0 ^ 2*y +
      c0 ^ 256*c0 ^ 2*l +
      b2 ^ 256*b1 ^ 2*h ^ 2 +
      b1 ^ 256*(c0*b2)*h ^ 2 +
      b1 ^ 256*(c0*b1)*h +
      (b2 ^ 256*d0 ^ 2+b1 ^ 256*(c0*d0)+d0 ^ 256*c0 ^ 2)=0:=by
    have hsq:(P+y*c0) ^ 2=b2 ^ 2*h ^ 4+b1 ^ 2*h ^ 2+d0 ^ 2+y ^ 2*c0 ^ 2:=by
      unfold P
      linear_combination (b2*b1*h ^ 3+b2*d0*h ^ 2+b1*d0*h+P*y * c0)*cH
    change b2 ^ 256*(P+y*c0) ^ 2+b1 ^ 256*c0*(P+y*c0) +
      (d0 ^ 256+l*c0 ^ 256)*c0 ^ 2=0 at rel
    rw [hsq] at rel
    unfold P at rel
    linear_combination rel
  have mul_top (u v:F[X]) (d:ℕ) (hu:u.natDegree<=d) (hv:v.natDegree<=d) :
      (u*v).coeff (2*d)=u.coeff d*v.coeff d:=by
    rw [coeff_mul,Finset.sum_eq_single (d,d)]
    · rintro ⟨a,b⟩ mem ne
      have hab:a+b=2*d:=Finset.mem_antidiagonal.mp mem
      by_cases ha:a=d
      · have hb:b ≠ d:=fun h => ne (Prod.ext ha h)
        omega
      · by_cases ha' : a < d
        · rw [coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega)),mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega)),zero_mul]
    · intro h';exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h'
  have sq_top (u:F[X]) (d:ℕ) (hd:u.natDegree<=d):(u ^ 2).coeff (2*d)=u.coeff d ^ 2:=by
    rw [_root_.sq,_root_.sq];exact mul_top u u d hd hd
  have deg_drop (u:F[X]) (d:ℕ) (hd:u.natDegree<=d+1) (hz:u.coeff (d+1)=0) :
      u.natDegree<=d:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he:n=d+1
    · rw [he,hz]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have bG:(d0 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have dcd:(c0*d0).natDegree<=5:=natDegree_mul_le.trans (by omega)
  have bl:(c0 ^ 2).natDegree<=4:=by rw [natDegree_pow];omega
  by_cases hb2z:b2=0
  · subst hb2z
    have bH:(c0*b1).natDegree<=4:=natDegree_mul_le.trans (by omega)
    have hkill (q s:ℕ) (hs:s<=4):c0.coeff q ^ 256*(c0 ^ 2).coeff s=0:=by
      have eqAt (ri:Fin 2) :
          (b1.coeff q ^ 256*(c0 ^ 2).coeff s)*y.coeff (if ri=0 then 128 else 64) +
          (c0.coeff q ^ 256*(c0 ^ 2).coeff s)*l.coeff (if ri=0 then 128 else 64)=0:=by
        let r:=if ri=0 then 128 else 64
        have bf:r+s < 256:=by fin_cases ri <;> simp [r] <;> omega
        have hz:=congrArg (fun f:F[X] => f.coeff (256*q+(r+s))) expEq
        rw [coeff_zero] at hz
        have hclean {P0:F[X]} (hP:a8 0 7 P0) :
            ∀ e j:ℕ,j<=4->P0.coeff e ≠ 0->(e+j) % 256=r+s->e=r/\j=s:=by
          intro e j hj he hmod
          obtain ⟨k,_,hk,rfl⟩:=hP e he
          fin_cases ri
          · change (2 ^ k+j) % 256=128+s at hmod
            change 2 ^ k=128/\j=s
            interval_cases k <;> omega
          · change (2 ^ k+j) % 256=64+s at hmod
            change 2 ^ k=64/\j=s
            interval_cases k <;> omega
        have sy:=uwf (u:=b1) (v:=c0 ^ 2) (P:=y) (q:=q) bl hs bf (hclean bF)
        have sl:=uwf (u:=c0) (v:=c0 ^ 2) (P:=l) (q:=q) bl hs bf (hclean bL)
        have shz:(b1 ^ 256*(c0*b1)*h).coeff (256*q+(r+s))=0:=by
          apply am bH bf
          intro e j hj he
          obtain ⟨k,_,hk,rfl⟩:=bx e he
          have:2 ^ k<=32:=Nat.pow_le_pow_right (by decide) hk
          have cg:2 ^ k+j < 256:=by omega
          fin_cases ri
          · change (2 ^ k+j) % 256 ≠ 128+s;rw [Nat.mod_eq_of_lt cg];omega
          · change (2 ^ k+j) % 256 ≠ 64+s;rw [Nat.mod_eq_of_lt cg];omega
        have bE:(b1 ^ 256*(c0*d0)).coeff (256*q+(r+s))=0:=
          uxx dcd bf (by fin_cases ri <;> simp [r] <;> omega)
        have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*q+(r+s))=0:=
          uxx bl bf (by fin_cases ri <;> simp [r] <;> omega)
        simp only [zero_pow (by decide:(256:ℕ) ≠ 0),zero_pow (by decide:(2:ℕ) ≠ 0),
          zero_mul,mul_zero,zero_add,add_zero,coeff_add,sy,sl,shz,bE,bg2] at hz
        exact hz
      have e7:=eqAt 0
      have e6:=eqAt 1
      simp only [↓reduceIte,Fin.isValue,Fin.reduceEq] at e7 e6
      have cF:y.coeff 128 = η (ab kEk 0 7):=by simpa [y] using uyz η kEk 0 7
      have cP:y.coeff 64 = η (ab kEk 0 6):=by simpa [y] using uyz η kEk 0 6
      have cx:l.coeff 128 = η (ab low6 0 7):=by simpa [l] using uyz η low6 0 7
      have cB:l.coeff 64 = η (ab low6 0 6):=by simpa [l] using uyz η low6 0 6
      rw [cF,cx] at e7
      rw [cP,cB] at e6
      have detEq:(c0.coeff q ^ 256*(c0 ^ 2).coeff s) *
          η (ab kEk 0 7*ab low6 0 6+ab kEk 0 6*ab low6 0 7)=0:=by
        have cU:(2:F)=0:=CharTwo.two_eq_zero
        simp only [map_add,map_mul]
        linear_combination η (ab kEk 0 7)*e6 - η (ab kEk 0 6)*e7 +
          (c0.coeff q ^ 256*(c0 ^ 2).coeff s * η (ab kEk 0 6) * η (ab low6 0 7))*cU
      exact (mul_eq_zero.mp detEq).resolve_right ((map_ne_zero η).mpr b9)
    have c2:c0.coeff 2=0:=by
      have h:=hkill 2 4 (by decide)
      rw [sq_top c0 2 bm] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 2 ^ 258=0 by linear_combination h)
    have bO:c0.natDegree<=1:=deg_drop c0 1 bm c2
    have c1:c0.coeff 1=0:=by
      have h:=hkill 1 2 (by decide)
      rw [sq_top c0 1 bO] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 1 ^ 258=0 by linear_combination h)
    have bm' : c0.natDegree<=0:=deg_drop c0 0 bO c1
    have cw:c0.coeff 0=0:=by
      have h:=hkill 0 0 (by decide)
      rw [sq_top c0 0 bm'] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 0 ^ 258=0 by linear_combination h)
    apply cj
    ext n
    rcases n with _|_ | _|n
    · exact cw
    · exact c1
    · exact c2
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have stepA (d:ℕ) (hd:d<=2) (bN:b2.natDegree<=d) (bK:b1.natDegree<=d)
      (hc:c0.natDegree<=d) :
      b2.coeff d=0/\b1.coeff d=0/\c0.coeff d=0:=by
    have atQ (q:ℕ) :
        b2.coeff q ^ 256*b2.coeff d ^ 2=0/\
        b2.coeff q ^ 256*c0.coeff d ^ 2=0/\
        b1.coeff q ^ 256*c0.coeff d ^ 2=0/\
        c0.coeff q ^ 256*c0.coeff d ^ 2=0/\
        (b2.coeff q ^ 256*b1.coeff d ^ 2+b1.coeff q ^ 256*(c0.coeff d*b2.coeff d))=0/\
        b1.coeff q ^ 256*(c0.coeff d*b1.coeff d)=0:=by
      have hsys (ri:Fin 5) :
          (b2.coeff q ^ 256*b2.coeff d ^ 2) * η (YKN (mat56.getD ri.val []) 0) +
          (b2.coeff q ^ 256*c0.coeff d ^ 2) * η (YKN (mat56.getD ri.val []) 1) +
          (b1.coeff q ^ 256*c0.coeff d ^ 2) * η (YKN (mat56.getD ri.val []) 2) +
          (c0.coeff q ^ 256*c0.coeff d ^ 2) * η (YKN (mat56.getD ri.val []) 3) +
          (b2.coeff q ^ 256*b1.coeff d ^ 2+b1.coeff q ^ 256*(c0.coeff d*b2.coeff d)) *
            η (YKN (mat56.getD ri.val []) 4) +
          (b1.coeff q ^ 256*(c0.coeff d*b1.coeff d)) *
            η (YKN (mat56.getD ri.val []) 5)=0:=by
        have bf:aj ri+2*d < 256:=by fin_cases ri <;> simp [aj] <;> omega
        have hz:=congrArg (fun f:F[X] => f.coeff (256*q+(aj ri+2*d))) expEq
        rw [coeff_zero] at hz
        have cl {lo hi:ℕ} {P0:F[X]} (hhi:hi<=8) (hP:a8 lo hi P0) :
            ∀ e j:ℕ,j<=2*d->P0.coeff e ≠ 0->(e+j) % 256=aj ri+2*d →
              e=aj ri/\j=2*d:=by
          intro e j hj he hmod
          obtain ⟨k,_,hk,rfl⟩:=hP e he
          exact be ri ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨j,by omega⟩ hj hmod
        have cs:(b2 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have bW:(b1 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have bo:(c0 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have bP:(c0*b2).natDegree<=2*d:=natDegree_mul_le.trans (by omega)
        have bQ:(c0*b1).natDegree<=2*d:=natDegree_mul_le.trans (by omega)
        have s0:=uwf (u:=b2) (v:=b2 ^ 2) (P:=h ^ 4) (q:=q) cs le_rfl bf (cl (by decide) cW)
        have s1:=uwf (u:=b2) (v:=c0 ^ 2) (P:=y ^ 2) (q:=q) bo le_rfl bf (cl (by decide) cT)
        have s2:=uwf (u:=b1) (v:=c0 ^ 2) (P:=y) (q:=q) bo le_rfl bf (cl (by decide) bF)
        have s3:=uwf (u:=c0) (v:=c0 ^ 2) (P:=l) (q:=q) bo le_rfl bf (cl (by decide) bL)
        have cy:=uwf (u:=b2) (v:=b1 ^ 2) (P:=h ^ 2) (q:=q) bW le_rfl bf (cl (by decide) cm)
        have cN:=uwf (u:=b1) (v:=c0*b2) (P:=h ^ 2) (q:=q) bP le_rfl bf (cl (by decide) cm)
        have s5:=uwf (u:=b1) (v:=c0*b1) (P:=h) (q:=q) bQ le_rfl bf (cl (by decide) bx)
        have cO:(b2 ^ 256*d0 ^ 2).coeff (256*q+(aj ri+2*d))=0:=
          uxx bG bf (by fin_cases ri <;> simp [aj] <;> omega)
        have bE:(b1 ^ 256*(c0*d0)).coeff (256*q+(aj ri+2*d))=0:=
          uxx dcd bf (by fin_cases ri <;> simp [aj] <;> omega)
        have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*q+(aj ri+2*d))=0:=
          uxx bl bf (by fin_cases ri <;> simp [aj] <;> omega)
        simp only [coeff_add,s0,s1,s2,s3,cy,cN,s5,cO,bE,bg2,add_zero,
          sq_top b2 d bN,sq_top b1 d bK,sq_top c0 d hc,
          mul_top c0 b2 d hc bN,mul_top c0 b1 d hc bK] at hz
        have eval6 (k:ℕ) (hr:aj ri=2 ^ k) :
            (h ^ 4).coeff (aj ri) = η (ab kEl 2 k)/\
            (y ^ 2).coeff (aj ri) = η (ab kEk 1 k)/\
            y.coeff (aj ri) = η (ab kEk 0 k)/\
            l.coeff (aj ri) = η (ab low6 0 k)/\
            (h ^ 2).coeff (aj ri) = η (ab kEl 1 k)/\
            h.coeff (aj ri) = η (ab kEl 0 k):=by
          rw [hr]
          refine ⟨?_,?_,?_,?_,?_,?_⟩
          · simpa [h] using uyz η kEl 2 k
          · simpa [y] using uyz η kEk 1 k
          · simpa [y] using uyz η kEk 0 k
          · simpa [l] using uyz η low6 0 k
          · simpa [h] using uyz η kEl 1 k
          · simpa [h] using uyz η kEl 0 k
        fin_cases ri
        · obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 7 (by decide)
          simp only [mat56,row6,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        · obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 6 (by decide)
          simp only [mat56,row6,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        · obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 5 (by decide)
          simp only [mat56,row6,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        · obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 4 (by decide)
          simp only [mat56,row6,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        · obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 3 (by decide)
          simp only [mat56,row6,YKN,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
      have syz :
          (b2.coeff q ^ 256*c0.coeff d ^ 2) *
            (b2.coeff q ^ 256*b1.coeff d ^ 2+b1.coeff q ^ 256*(c0.coeff d*b2.coeff d)) ^ 2 *
            (b1.coeff q ^ 256*c0.coeff d ^ 2) ^ 4 +
          (b2.coeff q ^ 256*c0.coeff d ^ 2) ^ 3 *
            (b1.coeff q ^ 256*(c0.coeff d*b1.coeff d)) ^ 4 +
          (b2.coeff q ^ 256*b2.coeff d ^ 2) *
            (b1.coeff q ^ 256*c0.coeff d ^ 2) ^ 6=0:=by
        have h2:(2:F)=0:=CharTwo.two_eq_zero
        linear_combination
          (b2.coeff q ^ 256*b1.coeff d ^ 2*b1.coeff q ^ 256*c0.coeff d*b2.coeff d *
            b2.coeff q ^ 256*c0.coeff d ^ 2*(b1.coeff q ^ 256*c0.coeff d ^ 2) ^ 4 +
           b2.coeff q ^ 768*b1.coeff q ^ 1024*b1.coeff d ^ 4*c0.coeff d ^ 10 +
           b2.coeff q ^ 256*b1.coeff q ^ 1536*b2.coeff d ^ 2*c0.coeff d ^ 12)*h2
      exact ba η _ _ _ _ _ _ hsys syz
    have bC:b2.coeff d=0:=by
      have h:=(atQ d).1
      rw [← pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have bY:c0.coeff d=0:=by
      have h:=(atQ d).2.2.2.1
      rw [← pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have ci:b1.coeff d=0:=by
      have h:=(atQ b2.natDegree).2.2.2.2.1
      rw [bC,mul_zero,mul_zero,add_zero] at h
      have cQ:b2.coeff b2.natDegree ^ 256 ≠ 0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb2z)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left cQ)
    exact ⟨bC,ci,bY⟩
  obtain ⟨bM,ch,bB⟩:=stepA 2 (by decide) cv bZ bm
  have bq:=deg_drop b2 1 cv bM
  have bu:=deg_drop b1 1 bZ ch
  have bt:=deg_drop c0 1 bm bB
  obtain ⟨c9,cq,bA⟩:=stepA 1 (by decide) bq bu bt
  have bD:=deg_drop b2 0 bq c9
  have bJ:=deg_drop b1 0 bu cq
  have bI:=deg_drop c0 0 bt bA
  obtain ⟨_,_,bV⟩:=stepA 0 (by decide) bD bJ bI
  apply cj
  ext n
  rcases n with _|_ | _|n
  · exact bV
  · exact bA
  · exact bB
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
end BitHelpers
end uADQ
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
