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
private theorem Tu {m:ℕ} (hn:h ≠ 0) (v:Fin (m+1) ->F[X])
    (Kw:∀ i,(v i).natDegree<h.natDegree) (z:(∑ i,h ^ i.val*v i)=0):
    ∀ i,v i=0:=by
  intro i
  by_contra hi
  have ne:(Finset.univ.filter (fun j=>v j ≠ 0)).Nonempty:=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,mx⟩:=Finset.exists_max_image _ (fun t=>t.val) ne
  have nz:v j ≠ 0:=(Finset.mem_filter.mp hj).2
  have dn:=natDegree_mul (pow_ne_zero j.val hn) nz
  rw [natDegree_pow] at dn
  have e:=congrArg (fun q:F[X]=>q.coeff (h ^ j.val*v j).natDegree) z
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single j] at e
  . exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn) nz)) (by
      rwa [coeff_natDegree] at e)
  . intro k _ kj
    by_cases zk:v k=0
    . rw [zk,mul_zero,coeff_zero]
    have le:=mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zk⟩)
    have lt:k.val+1<=j.val:=by have ne':k.val ≠ j.val:=fun t=>kj (Fin.ext t);omega
    have t:=Nat.mul_le_mul_right h.natDegree lt
    rw [add_mul,one_mul] at t
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow,dn]
    have:=Kw k
    omega
  . simp
theorem Frame.u4e (f:Frame S P D h l p) (hd:h.natDegree=D) (_hp:0<D) (c:ℕ)
    (cc:max S.e.natDegree p.natDegree<=c):
    ABj S 1 0 c (1:F[X])/\ ABj S 1 0 c h:=by
  have e0:ABj S 1 0 c (1:F[X]):=by
    refine ⟨AFa S.e,(AiC S.e).trans ((le_max_left _ _).trans cc),?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one,A5b,pow_one,pow_zero,mul_one,one_mul]
  have e1:ABj S 1 0 c h:=by
    refine ⟨AFa S.e*C h -AFa p,?_,?_⟩
    . apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc
      apply max_le_max _ (AiC p)
      exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (AiC S.e) (natDegree_C h).le)
    intro R _ _ σ x y nil hJ hU he
    rw [f.ej,eval₂_add,eval₂_mul] at hJ
    simp only [pow_one,pow_zero,one_mul,map_sub,map_mul,A5b,BYq]
    change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
    rw [f.high R σ x y]
    linear_combination hJ
  exact ⟨e0,e1⟩
theorem Frame.uDGl (f:Frame S P D h l p) (hd:h.natDegree=D)
    (m n k c r M:ℕ) (cc:max S.e.natDegree p.natDegree<=c)
    (dk:k<D) (du:m*D+k<S.U.natDegree)
    (pos:0<r) (low:r<=P) (high:m*D+n*S.U.natDegree+k<(M+1)*r)
    (count:(m*c+k+1)*r<(m+1)*(n+1)*(k+1)):Cut S M:=by
  have hn:h ≠ 0:=by intro z;rw [z,natDegree_zero] at hd;omega
  obtain ⟨e0,e1⟩:=f.u4e hd (by omega) c cc
  obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
  have dv:(S.e ^ S.ℓ).natDegree<=S.U.natDegree:=by rw [natDegree_pow,f.len,f.top];omega
  let v:=S.e ^ S.ℓ
  let B (z:Fin (n+1) × Fin (m+1) × Fin (k+1)):F[X]:=
    h ^ z.2.1.val*Polynomial.X ^ z.2.2.val*S.U ^ z.1.val*v ^ (n -z.1.val)
  have pk (z):ABj S m (n*S.ℓ) (m*c+k) (B z):=by
    have p1:ABj S m 0 (m*c) (h ^ z.2.1.val):=by
      have q:=(e0.pow (m -z.2.1.val)).mul (e1.pow z.2.1.val)
      have hz:z.2.1.val<=m:=by omega
      simp only [one_pow,one_mul,mul_one,mul_zero,zero_add] at q
      rw [<-add_mul,Nat.sub_add_cancel hz] at q
      exact q
    have p2:ABj S m 0 (m*c+k) (h ^ z.2.1.val*Polynomial.X ^ z.2.2.val):=
      (p1.shift z.2.2.val).raise (by omega)
    have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n -z.1.val))
    simp only [mul_zero,add_zero,zero_add] at u
    rw [<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
    exact u
  have top (z):(B z).natDegree<=m*D+n*S.U.natDegree+k:=by
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    have d1:(h ^ z.2.1.val*Polynomial.X ^ z.2.2.val).natDegree<=m*D+k:=by
      apply natDegree_mul_le.trans
      rw [natDegree_pow,hd,natDegree_X_pow]
      exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (by omega)
    have d2:(S.U ^ z.1.val).natDegree+(v ^ (n -z.1.val)).natDegree<=n*S.U.natDegree:=by
      rw [natDegree_pow,natDegree_pow]
      apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
      rw [<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
    omega
  have inj (w:Fin (n+1) × Fin (m+1) × Fin (k+1) ->F) (ne:w ≠ 0):
      (∑ z,C (w z)*B z) ≠ 0:=by
    let rrow (j:Fin (n+1)) (i:Fin (m+1)):F[X]:=row (fun t=>w (j,i,t))
    let W (j:Fin (n+1)):F[X]:=∑ i:Fin (m+1),h ^ i.val*rrow j i
    have dW (j):(W j).natDegree<S.U.natDegree:=by
      apply lt_of_le_of_lt _ du
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply natDegree_mul_le.trans
      rw [natDegree_pow,hd]
      exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (BYu _)
    have pass (j) (hdv:S.U∣W j):W j=0:=by
      by_contra hnz
      exact (not_le_of_gt (dW j)) (natDegree_le_of_dvd hdv hnz)
    intro zero
    have rev:(∑ j:Fin (n+1),W (Fin.rev j)*v ^ j.val*S.U ^ (n -j.val))=
        ∑ j:Fin (n+1),W j*S.U ^ j.val*v ^ (n -j.val):=by
      rw [<-Equiv.sum_comp (Fin.revPerm)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev,Nat.add_sub_add_right]
      have hj:j.val<=n:=by omega
      rw [Nat.sub_sub_self hj]
      ring
    have eq0:(∑ j:Fin (n+1),W j*S.U ^ j.val*v ^ (n -j.val))=0:=by
      rw [<-zero,Fintype.sum_prod_type]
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
    rw [<-rev] at eq0
    have U4:=uk4.Er0 f.un f.AsZ n (fun j=>W (Fin.rev j))
      (fun j=>pass (Fin.rev j)) eq0
    have zW:∀ j,W j=0:=fun j=>by simpa [Fin.rev_rev] using U4 (Fin.rev j)
    apply ne
    funext ⟨j,i,t⟩
    have zi:=Tu hn (rrow j) (fun a=>(BYu _).trans_lt (by rwa [hd])) (zW j) i
    exact row_zero _ zi t
  have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1) × Fin (m+1) × Fin (k+1)):=by
    simp only [Fintype.card_prod,Fintype.card_fin]
    have:=count
    nlinarith
  obtain ⟨g,gn,dg,w⟩:=BhN S B m (n*S.ℓ) (m*c+k) r _ pk top inj
    (by rwa [f.len]) nc
  exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
end RectAndAxis61
namespace uADQ
variable {F:Type} [Field F]
def BVA:List BF64:=
  [HE 90132330843689587,HE 10350846048616532803,HE 6408802207450598605,
   HE 1394355242559128147,HE 3108625154537852106,HE 4073375863315135197,
   HE 6610380169721169096,HE 7445710693482303179]
def BY2:List BF64:=
  [HE 9365273550423700524,HE 12196315139988160447,HE 4351768033929145628,
   HE 13314419174675038603,HE 17020920402517488704,1]
theorem Jr2 [CharP F 2] (η:BF64→+*F):
    linear η AAZ=linear η BVA+(linear η BY2) ^ 256:=by
  have h:AAZ=plus BVA (shift 8 BY2):=by decide+kernel
  rw [show (256:ℕ)=2 ^ 8 by decide,ujc,h]
  unfold linear
  rw [Agc]
section BitHelpers
variable [CharP F 2]
private def K7 (lo hi:ℕ) (f:F[X]):Prop:=
  ∀ n:ℕ,f.coeff n ≠ 0 ->∃ k:ℕ,lo<=k/\ k<=hi/\ n=2 ^ k
private theorem factor {p q:F[X]} {m:ℕ} (h:(p*q).coeff m ≠ 0):
    ∃ i j:ℕ,i+j=m/\ p.coeff i ≠ 0/\ q.coeff j ≠ 0:=by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private theorem Pe (η:BF64→+*F) (xs:List BF64):
    (linear η xs).coeff 0=0:=by
  have U7:∀ (ys:List BF64) (q:F[X]),q.coeff 0=0 ->
      (ucw.leval (C.comp η) ys q).coeff 0=0:=by
    intro ys
    induction ys with
    | nil=>intro q _;simp [ucw.leval]
    | cons a as iha=>
      intro q hq
      rw [ucw.leval,coeff_add,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
      simp only [RingHom.comp_apply,coeff_C_zero,hq,mul_zero,zero_add]
      exact iha (q ^ 2) (by rw [_root_.sq,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,hq,mul_zero])
  exact U7 xs Polynomial.X (by simp)
private theorem Lx (η:BF64→+*F) (xs:List BF64) (hi:ℕ) (hl:xs.length<=hi+1):
    K7 0 hi (linear η xs):=by
  intro n hn
  have AOH:n<=2 ^ hi:=(le_natDegree_of_ne_zero hn).trans (ujC η xs hi hl)
  have AGG:0<n:=by
    by_contra! h0
    have hz:n=0:=by omega
    subst hz
    exact hn (Pe η xs)
  obtain ⟨k,hk⟩:=ueW η xs n AGG hn
  have hle:k<=hi:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (hk ▸ AOH)
  exact ⟨k,Nat.zero_le k,hle,hk⟩
private theorem Lw {lo hi:ℕ} {f:F[X]} (hf:K7 lo hi f):
    K7 (lo+1) (hi+1) (f ^ 2):=by
  intro n hn
  obtain ⟨j,hj,hc⟩:=uiL f 1 n (by simpa using hn)
  obtain ⟨k,hlo,hhi,rfl⟩:=hf j hc
  refine ⟨k+1,by omega,by omega,?_⟩
  rw [pow_succ',Nat.mul_comm]
  simpa using hj
private theorem N9 {lo hi:ℕ} {f:F[X]} (hf:K7 lo hi f):
    K7 (lo+2) (hi+2) (f ^ 4):=by
  have h:=Lw (Lw hf)
  rwa [<-pow_mul] at h
private theorem Tf (u:F[X]) (q:ℕ):
    (u ^ 256).coeff (256*q)=u.coeff q ^ 256:=by
  have eq:u=∑ n∈u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
  conv_lhs=>rw [eq]
  rw [show (256:ℕ)=2 ^ 8 by decide,sum_pow_char_pow,finsetSum_coeff]
  by_cases hq:q∈u.support
  . rw [Finset.sum_eq_single q]
    . simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm q (2 ^ 8))]
    . intro b _ UN
      simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2 ^ 8 ≠ 2 ^ 8*q by omega)]
    . intro h;exact absurd hq h
  . rw [Finset.sum_eq_zero]
    . have hz:u.coeff q=0:=notMem_support_iff.mp hq
      rw [hz,zero_pow (by decide:(2:ℕ) ^ 8 ≠ 0)]
    . intro b hb
      have UN:b ≠ q:=fun h=>hq (h ▸ hb)
      simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2 ^ 8 ≠ 2 ^ 8*q by omega)]
private theorem To {u v:F[X]} {n:ℕ}
    (hn:(u ^ 256*v).coeff n ≠ 0):
    ∃ k j:ℕ,256*k+j=n/\ u.coeff k ≠ 0/\ v.coeff j ≠ 0:=by
  obtain ⟨a,j,e,ha,hj⟩:=factor hn
  obtain ⟨k,hk,huk⟩:=uiL u 8 a (by simpa using ha)
  exact ⟨k,j,by norm_num at hk;omega,huk,hj⟩
private theorem LC {u v P:F[X]} {q r s D:ℕ}
    (dv:v.natDegree<=D) (hs:s<=D) (hr:r+s<256)
    (clean:∀ e d:ℕ,d<=D ->P.coeff e ≠ 0 ->(e+d) % 256=r+s ->e=r/\ d=s):
    (u ^ 256*v*P).coeff (256*q+(r+s))=u.coeff q ^ 256*v.coeff s*P.coeff r:=by
  rw [mul_assoc,coeff_mul]
  rw [Finset.sum_eq_single (256*q,r+s)]
  . rw [Tf,coeff_mul,Finset.sum_eq_single (s,r)]
    . ring
    . rintro ⟨d,e⟩ mem ne
      have hde:d+e=r+s:=Finset.mem_antidiagonal.mp mem
      by_cases hvd:v.coeff d=0
      . rw [hvd,zero_mul]
      by_cases hpe:P.coeff e=0
      . rw [hpe,mul_zero]
      have hd:d<=D:=(le_natDegree_of_ne_zero hvd).trans dv
      obtain ⟨rfl,rfl⟩:=clean e d hd hpe (by rw [add_comm,hde,Nat.mod_eq_of_lt hr])
      exact absurd rfl ne
    . intro h;exact absurd (Finset.mem_antidiagonal.mpr (add_comm s r)) h
  . rintro ⟨a,b⟩ mem ne
    have hab:a+b=256*q+(r+s):=Finset.mem_antidiagonal.mp mem
    by_cases ha:(u ^ 256).coeff a=0
    . rw [ha,zero_mul]
    by_cases hb:(v*P).coeff b=0
    . rw [hb,mul_zero]
    obtain ⟨m,hm,_⟩:=uiL u 8 a (by simpa using ha)
    obtain ⟨d,e,hde,hvd,hpe⟩:=factor hb
    have hd:d<=D:=(le_natDegree_of_ne_zero hvd).trans dv
    have Axs:(e+d) % 256=r+s:=by
      have ha':a=256*m:=by norm_num at hm;omega
      have:b % 256=(r+s) % 256:=by omega
      rw [Nat.mod_eq_of_lt hr] at this
      rwa [add_comm,hde]
    obtain ⟨her,hds⟩:=clean e d hd hpe Axs
    have hbr:b=r+s:=by omega
    have haq:a=256*q:=by omega
    exact absurd (Prod.ext haq hbr) ne
  . intro h;exact absurd (Finset.mem_antidiagonal.mpr (rfl:256*q+(r+s)=256*q+(r+s))) h
private theorem MP {u v P:F[X]} {q r s D:ℕ}
    (dv:v.natDegree<=D) (hr:r+s<256)
    (AUr:∀ e d:ℕ,d<=D ->P.coeff e ≠ 0 ->(e+d) % 256 ≠ r+s):
    (u ^ 256*v*P).coeff (256*q+(r+s))=0:=by
  rw [mul_assoc]
  by_contra hnz
  obtain ⟨k,b,e,_,hb⟩:=To hnz
  obtain ⟨d,ep,hde,hvd,hpe⟩:=factor hb
  have hd:d<=D:=(le_natDegree_of_ne_zero hvd).trans dv
  have Axs:(ep+d) % 256=r+s:=by
    have:b % 256=(r+s) % 256:=by omega
    rw [Nat.mod_eq_of_lt hr] at this
    rwa [add_comm,hde]
  exact AUr ep d hd hpe Axs
private theorem LI {u v:F[X]} {q r s D:ℕ}
    (dv:v.natDegree<=D) (hr:r+s<256) (hlo:D<r+s):
    (u ^ 256*v).coeff (256*q+(r+s))=0:=by
  have h:=MP (u:=u) (v:=v) (P:=1) (q:=q) (r:=r) (s:=s)
    (D:=D) dv hr (by
      intro e d hd h1
      have he:e=0:=by
        by_contra UA
        exact h1 (by simp [coeff_one,UA])
      subst he;omega)
  simpa using h
private def K3 (xs:List BF64) (sh:ℕ) (k:ℕ):BF64:=
  if k<sh then 0 else (pI xs (k -sh)) ^ (2 ^ sh)
private theorem LL (η:BF64→+*F) (xs:List BF64) (sh k:ℕ):
    ((linear η xs) ^ (2 ^ sh)).coeff (2 ^ k)=η (K3 xs sh k):=by
  let p:=linear η xs
  have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
  change (p ^ (2 ^ sh)).coeff (2 ^ k)=_
  conv_lhs=>rw [eq]
  rw [sum_pow_char_pow,finsetSum_coeff]
  unfold K3
  by_cases h:k<sh
  . rw [if_pos h,map_zero]
    apply Finset.sum_eq_zero
    intro n hn
    have AGG:0<n:=by
      by_contra! h0
      have hz:n=0:=by omega
      subst hz
      exact (mem_support_iff.mp hn) (Pe η xs)
    have hlt:2 ^ k<2 ^ sh:=Nat.pow_lt_pow_right (by decide:1<2) h
    have hge:2 ^ sh<=n*2 ^ sh:=Nat.le_mul_of_pos_left _ AGG
    simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show n*2 ^ sh ≠ 2 ^ k by omega)]
  . rw [if_neg h,map_pow]
    have BUH:2 ^ (k -sh)*2 ^ sh=2 ^ k:=by rw [<-pow_add,Nat.sub_add_cancel (by omega)]
    by_cases AEr:2 ^ (k -sh)∈p.support
    . rw [Finset.sum_eq_single (2 ^ (k -sh))]
      . simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos BUH,p,uek]
      . intro b _ hb
        have UA:b*2 ^ sh ≠ 2 ^ k:=fun heq=>
          hb (Nat.eq_of_mul_eq_mul_right (by positivity:0<2 ^ sh) (heq.trans BUH.symm))
        simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg UA]
      . intro h';exact absurd AEr h'
    . rw [Finset.sum_eq_zero]
      . have hz:p.coeff (2 ^ (k -sh))=0:=notMem_support_iff.mp AEr
        simp only [p,uek] at hz
        rw [hz,zero_pow (by positivity)]
      . intro b hb
        have UA:b*2 ^ sh ≠ 2 ^ k:=fun heq=>
          AEr ((Nat.eq_of_mul_eq_mul_right (by positivity:0<2 ^ sh) (heq.trans BUH.symm)) ▸ hb)
        simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg UA]
private theorem U1 {p q r:F[X]} {lo1 hi1 lo2 hi2 lo3 hi3:ℕ}
    (hp:K7 lo1 hi1 p) (hq:K7 lo2 hi2 q) (hr:K7 lo3 hi3 r)
    {a b c:ℕ} (ha:a<b) (hb:b<c):
    (p*q*r).coeff (2 ^ a+2 ^ b+2 ^ c)=
      (p.coeff (2 ^ a)*q.coeff (2 ^ b)+p.coeff (2 ^ b)*q.coeff (2 ^ a))*r.coeff (2 ^ c)+
      (p.coeff (2 ^ a)*q.coeff (2 ^ c)+p.coeff (2 ^ c)*q.coeff (2 ^ a))*r.coeff (2 ^ b)+
      (p.coeff (2 ^ b)*q.coeff (2 ^ c)+p.coeff (2 ^ c)*q.coeff (2 ^ b))*r.coeff (2 ^ a):=by
  have Mc:∀ x y u v:ℕ,x<y ->2 ^ u+2 ^ v=2 ^ x+2 ^ y ->
      (u=x/\ v=y) \/(u=y/\ v=x):=by
    intro x y u v hxy huv
    have hm:max u v=y:=by
      have hge:y<=max u v:=by
        by_contra! hlt
        have hu:2 ^ u<=2 ^ (y -1):=Nat.pow_le_pow_right (by decide) (by omega)
        have hv:2 ^ v<=2 ^ (y -1):=Nat.pow_le_pow_right (by decide) (by omega)
        have:2 ^ y=2*2 ^ (y -1):=by
          conv_lhs=>rw [<-Nat.sub_add_cancel (by omega:1<=y),pow_succ']
        have:0<2 ^ x:=by positivity
        omega
      have hle:max u v<=y:=by
        by_contra! hgt
        have EeD:2 ^ (y+1)<=2 ^ max u v:=Nat.pow_le_pow_right (by decide) (by omega)
        have CfE:2 ^ max u v<=2 ^ u+2 ^ v:=by
          rcases le_total u v with h | h<;>simp [max_eq_left,max_eq_right,h]
        have hx':2 ^ x<2 ^ y:=Nat.pow_lt_pow_right (by decide) hxy
        have:2 ^ (y+1)=2*2 ^ y:=by rw [pow_succ']
        omega
      omega
    rcases le_total u v with h | h
    . rw [max_eq_right h] at hm;subst hm
      have UD:2 ^ u=2 ^ x:=by omega
      exact .inl ⟨Nat.pow_right_injective (by decide:1<2) UD,rfl⟩
    . rw [max_eq_left h] at hm;subst hm
      have UE:2 ^ v=2 ^ x:=by omega
      exact .inr ⟨rfl,Nat.pow_right_injective (by decide:1<2) UE⟩
  have Q0:∀ i j k:ℕ,2 ^ i+2 ^ j+2 ^ k=2 ^ a+2 ^ b+2 ^ c ->
      (i=a/\ j=b/\ k=c) \/(i=b/\ j=a/\ k=c) \/
      (i=a/\ j=c/\ k=b) \/(i=c/\ j=a/\ k=b) \/
      (i=b/\ j=c/\ k=a) \/(i=c/\ j=b/\ k=a):=by
    intro i j k heq
    have CfF:max i (max j k)=c:=by
      have lt2 (x:ℕ) (hx:x<c):2 ^ x<=2 ^ (c -1):=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hge:c<=max i (max j k):=by
        by_contra! hlt
        have hi1:i<=c -1:=by omega
        have hj1:j<=c -1:=by omega
        have hk1:k<=c -1:=by omega
        have hc:2 ^ c=2*2 ^ (c -1):=by
          conv_lhs=>rw [<-Nat.sub_add_cancel (by omega:1<=c),pow_succ']
        have S0:2 ^ (c -1)=2*2 ^ (c -2):=by
          conv_lhs=>rw [show c -1=(c -2)+1 by omega,pow_succ']
        have N1:∀ x:ℕ,2 ^ x ≠ 2 ^ a+2 ^ b:=by
          intro x hx
          have h2a:2 ^ a<2 ^ b:=Nat.pow_lt_pow_right (by decide) ha
          have hxb:b<x:=by
            by_contra! hle
            have:2 ^ x<=2 ^ b:=Nat.pow_le_pow_right (by decide) hle
            have:0<2 ^ a:=by positivity
            omega
          have:2 ^ (b+1)<=2 ^ x:=Nat.pow_le_pow_right (by decide) (by omega)
          have:2 ^ (b+1)=2*2 ^ b:=by rw [pow_succ']
          omega
        by_cases h1:i=c -1/\ j=c -1
        . rw [h1.1,h1.2] at heq;exact N1 k (by omega)
        by_cases h2:i=c -1/\ k=c -1
        . rw [h2.1,h2.2] at heq;exact N1 j (by omega)
        by_cases h3:j=c -1/\ k=c -1
        . rw [h3.1,h3.2] at heq;exact N1 i (by omega)
        have hbound:2 ^ i+2 ^ j+2 ^ k<=2 ^ c:=by
          have bnd (u v w:ℕ) (hu:u<=c -1) (hv:v<=c -2) (hw:w<=c -2):
              2 ^ u+2 ^ v+2 ^ w<=2 ^ c:=by
            have:=Nat.pow_le_pow_right (by decide:1<=2) hu
            have:=Nat.pow_le_pow_right (by decide:1<=2) hv
            have:=Nat.pow_le_pow_right (by decide:1<=2) hw
            linarith only [hc,S0,‹2 ^ u<=2 ^ (c -1)›,‹2 ^ v<=2 ^ (c -2)›,‹2 ^ w<=2 ^ (c -2)›]
          by_cases hic:i=c -1
          . exact bnd i j k hi1 (by omega) (by omega)
          by_cases hjc:j=c -1
          . have:=bnd j i k hj1 (by omega) (by omega);omega
          . have:=bnd k i j hk1 (by omega) (by omega);omega
        have HZ8:0<2 ^ a:=by positivity
        have Ilj:0<2 ^ b:=by positivity
        linarith only [heq,hbound,HZ8,Ilj]
      have hle:max i (max j k)<=c:=by
        by_contra! hgt
        have EeD:2 ^ (c+1)<=2 ^ max i (max j k):=
          Nat.pow_le_pow_right (by decide) (by omega)
        have Uh:2 ^ max i (max j k)<=2 ^ i+2 ^ j+2 ^ k:=by
          rcases le_total i (max j k) with h1 | h1
          . rw [max_eq_right h1]
            rcases le_total j k with h2 | h2
            . rw [max_eq_right h2];exact Nat.le_add_left _ _
            . rw [max_eq_left h2];exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
          . rw [max_eq_left h1];exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have ha':2 ^ a<2 ^ b:=Nat.pow_lt_pow_right (by decide) ha
        have hc1:2 ^ (c+1)=2*2 ^ c:=by rw [pow_succ']
        have hba:2 ^ a+2 ^ b<2 ^ c:=by
          have:2 ^ b<=2 ^ (c -1):=Nat.pow_le_pow_right (by decide) (by omega)
          have:2 ^ c=2*2 ^ (c -1):=by
            conv_lhs=>rw [<-Nat.sub_add_cancel (by omega:1<=c),pow_succ']
          omega
        omega
      omega
    by_cases hk:k=c
    . subst hk
      rcases Mc a b i j ha (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
    by_cases hj:j=c
    . subst hj
      rcases Mc a b i k ha (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
    have hi:i=c:=by omega
    subst hi
    rcases Mc a b j k ha (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
  let S:Finset (ℕ × ℕ):={(2 ^ a+2 ^ b,2 ^ c),(2 ^ a+2 ^ c,2 ^ b),(2 ^ b+2 ^ c,2 ^ a)}
  have sub:S ⊆ Finset.antidiagonal (2 ^ a+2 ^ b+2 ^ c):=by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only<;>omega
  have pair2 (x y:ℕ) (hxy:x<y):
      (p*q).coeff (2 ^ x+2 ^ y)=p.coeff (2 ^ x)*q.coeff (2 ^ y)+p.coeff (2 ^ y)*q.coeff (2 ^ x):=by
    let T:Finset (ℕ × ℕ):={(2 ^ x,2 ^ y),(2 ^ y,2 ^ x)}
    have JgT:T ⊆ Finset.antidiagonal (2 ^ x+2 ^ y):=by
      intro z hz
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only<;>omega
    rw [coeff_mul, <-Finset.sum_subset JgT]
    . have UA:(2:ℕ) ^ x ≠ 2 ^ y:=(Nat.pow_lt_pow_right (by decide) hxy).ne
      simp [T,UA]
    . rintro ⟨u,v⟩ mem out
      have huv:u+v=2 ^ x+2 ^ y:=Finset.mem_antidiagonal.mp mem
      simp only [T,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
      by_contra nz
      obtain ⟨i,_,_,rfl⟩:=hp u (left_ne_zero_of_mul nz)
      obtain ⟨j,_,_,rfl⟩:=hq v (right_ne_zero_of_mul nz)
      rcases Mc x y i j hxy huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      . exact out (.inl ⟨rfl,rfl⟩)
      . exact out (.inr ⟨rfl,rfl⟩)
  rw [coeff_mul, <-Finset.sum_subset sub]
  . have UJ:(2:ℕ) ^ a+2 ^ b ≠ 2 ^ a+2 ^ c:=by
      have:=Nat.pow_lt_pow_right (by decide:1<2) hb;omega
    have yR:(2:ℕ) ^ a+2 ^ b ≠ 2 ^ b+2 ^ c:=by
      have:=Nat.pow_lt_pow_right (by decide:1<2) (ha.trans hb);omega
    have h23:(2:ℕ) ^ a+2 ^ c ≠ 2 ^ b+2 ^ c:=by
      have:=Nat.pow_lt_pow_right (by decide:1<2) ha;omega
    simp only [S,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      UJ,yR,h23,false_and,or_self,not_false_eq_true,Finset.sum_singleton]
    rw [pair2 a b ha,pair2 a c (ha.trans hb),pair2 b c hb]
    ring
  . rintro ⟨u,v⟩ mem out
    have huv:u+v=2 ^ a+2 ^ b+2 ^ c:=Finset.mem_antidiagonal.mp mem
    simp only [S,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
    by_contra nz
    obtain ⟨x,y,hxy,hx,hy⟩:=factor (left_ne_zero_of_mul nz)
    obtain ⟨i,_,_,rfl⟩:=hp x hx
    obtain ⟨j,_,_,rfl⟩:=hq y hy
    obtain ⟨k,_,_,rfl⟩:=hr v (right_ne_zero_of_mul nz)
    have ACa:2 ^ i+2 ^ j+2 ^ k=2 ^ a+2 ^ b+2 ^ c:=by omega
    rcases Q0 i j k ACa with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    . exact out (.inl ⟨by omega,rfl⟩)
    . exact out (.inl ⟨by omega,rfl⟩)
    . exact out (.inr (.inl ⟨by omega,rfl⟩))
    . exact out (.inr (.inl ⟨by omega,rfl⟩))
    . exact out (.inr (.inr ⟨by omega,rfl⟩))
    . exact out (.inr (.inr ⟨by omega,rfl⟩))
private def m3 (LP:List BF64) (L5:ℕ) (LR:List BF64) (K6:ℕ)
    (Ls:List BF64) (Lo:ℕ) (a b c:ℕ):BF64:=
  (K3 LP L5 a*K3 LR K6 b+K3 LP L5 b*K3 LR K6 a)*K3 Ls Lo c+
  (K3 LP L5 a*K3 LR K6 c+K3 LP L5 c*K3 LR K6 a)*K3 Ls Lo b+
  (K3 LP L5 b*K3 LR K6 c+K3 LP L5 c*K3 LR K6 b)*K3 Ls Lo a
private theorem M8 (η:BF64→+*F)
    (LP:List BF64) (L5 hi1:ℕ) (hl1:LP.length<=hi1+1)
    (LR:List BF64) (K6 hi2:ℕ) (hl2:LR.length<=hi2+1)
    (Ls:List BF64) (Lo hi3:ℕ) (hl3:Ls.length<=hi3+1)
    (S5:L5<=2) (SE:K6<=2) (SF:Lo<=2)
    {a b c:ℕ} (ha:a<b) (hb:b<c):
    ((linear η LP) ^ (2 ^ L5)*(linear η LR) ^ (2 ^ K6)*(linear η Ls) ^ (2 ^ Lo)).coeff
      (2 ^ a+2 ^ b+2 ^ c)=η (m3 LP L5 LR K6 Ls Lo a b c):=by
  have supPow (xs:List BF64) (sh hi:ℕ) (hl:xs.length<=hi+1) (hsh:sh<=2):
      K7 sh (hi+sh) ((linear η xs) ^ (2 ^ sh)):=by
    have base:=Lx η xs hi hl
    interval_cases sh
    . simpa using base
    . simpa using Lw base
    . simpa using N9 base
  rw [U1 (supPow LP L5 hi1 hl1 S5) (supPow LR K6 hi2 hl2 SE)
    (supPow Ls Lo hi3 hl3 SF) ha hb]
  simp only [LL,m3,map_add,map_mul]
private def Awc (a b c:ℕ):List BF64:=
  [m3 ABx 0 BVA 1 BY2 2 a b c,
   m3 ABx 0 BVA 1 BY2 1 a b c,
   m3 ABx 0 BVA 0 BY2 2 a b c,
   m3 ABx 0 BVA 0 BY2 1 a b c,
   m3 ABx 0 BY2 0 BY2 1 a b c]
private def K9:List (List BF64):=
  [Awc 5 6 7,Awc 4 6 7,Awc 4 5 7,Awc 3 6 7,Awc 3 5 7]
private def P9:List BF64:=
  [HE 2766782908488194472,HE 4996257441767376419,HE 1497832288131543609,HE 10210815654308734616,HE 3132232426705442836]
private def PL:List BF64:=
  [HE 5844952066999373899,HE 2639307455967139970,HE 4118573422198086002,HE 12845074370936924841,HE 15693949636383653629]
private def PR:List BF64:=
  [HE 4838483714056839030,HE 1902061068131175622,HE 5347996088619925015,HE 8430610341997764968,HE 3508821424207969727]
private def M9 (v:List BF64):List BF64:=
  List.ofFn (fun j:Fin 5=>
    ∑ i:Fin 5,pI v i.val*pI (K9.getD i.val []) j.val)
private theorem T7:M9 P9=[1,0,0,0,0]:=by decide+kernel
private theorem T8:M9 PL=[0,0,0,1,0]:=by decide+kernel
private theorem T9:M9 PR=[0,0,0,0,1]:=by decide+kernel
private theorem Q4 (η:BF64→+*F) (x0 x1 x2 x3 x4:F)
    (h:∀ i:Fin 5,
      x0*η (pI (K9.getD i.val []) 0)+
      x1*η (pI (K9.getD i.val []) 1)+
      x2*η (pI (K9.getD i.val []) 2)+
      x3*η (pI (K9.getD i.val []) 3)+
      x4*η (pI (K9.getD i.val []) 4)=0):
    x0=0/\ x3=0/\ x4=0:=by
  have combine (v:List BF64) (b0 b1 b2 b3 b4:BF64)
      (hc:M9 v=[b0,b1,b2,b3,b4]):
      x0*η b0+x1*η b1+x2*η b2+x3*η b3+x4*η b4=0:=by
    have comb:∑ i:Fin 5,η (pI v i.val)*
        (x0*η (pI (K9.getD i.val []) 0)+
         x1*η (pI (K9.getD i.val []) 1)+
         x2*η (pI (K9.getD i.val []) 2)+
         x3*η (pI (K9.getD i.val []) 3)+
         x4*η (pI (K9.getD i.val []) 4))=0:=by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i,mul_zero]
    have col (j:Fin 5) (bj:BF64) (hj:(M9 v).getD j.val 0=bj):
        ∑ i:Fin 5,η (pI v i.val)*η (pI (K9.getD i.val []) j.val)=η bj:=by
      rw [<-hj]
      unfold M9
      simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,
        Option.getD_some,map_sum,map_mul]
    have c0:=col 0 b0 (by rw [hc];rfl)
    have c1:=col 1 b1 (by rw [hc];rfl)
    have c2:=col 2 b2 (by rw [hc];rfl)
    have c3:=col 3 b3 (by rw [hc];rfl)
    have c4:=col 4 b4 (by rw [hc];rfl)
    rw [<-c0, <-c1, <-c2, <-c3, <-c4]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      <-Finset.sum_add_distrib, <-Finset.sum_add_distrib, <-Finset.sum_add_distrib, <-Finset.sum_add_distrib]
    refine Eq.trans ?_ comb
    apply Finset.sum_congr rfl
    intro i _
    change x0*(η (pI v i.val)*η (pI (K9.getD i.val []) 0))+
      x1*(η (pI v i.val)*η (pI (K9.getD i.val []) 1))+
      x2*(η (pI v i.val)*η (pI (K9.getD i.val []) 2))+
      x3*(η (pI v i.val)*η (pI (K9.getD i.val []) 3))+
      x4*(η (pI v i.val)*η (pI (K9.getD i.val []) 4))=_
    ring
  refine ⟨?_,?_,?_⟩
  . have:=combine P9 1 0 0 0 0 T7;simpa using this
  . have:=combine PL 0 0 0 1 0 T8;simpa using this
  . have:=combine PR 0 0 0 0 1 T9;simpa using this
private def K2:Fin 5 ->ℕ
  | 0=>224 | 1=>208 | 2=>176 | 3=>200 | 4=>168
private theorem NL:
    ∀ i:Fin 9,2 ^ i.val=256 \/2 ^ i.val=128 \/2 ^ i.val=64 \/(1<=2 ^ i.val/\ 2 ^ i.val<=32):=by decide
private theorem Pq:
    ∀ i:Fin 9,2 ^ i.val=256 \/(1<=2 ^ i.val/\ 2 ^ i.val<=4) \/(8<=2 ^ i.val/\ 2 ^ i.val<=128/\ 8∣2 ^ i.val):=by decide
private theorem MT:
    ∀ r:Fin 5,168<=K2 r/\ K2 r<=224/\ (K2 r<=176 \/200<=K2 r)/\ 8∣K2 r:=by decide
private theorem Po (i j:Fin 9) (ri:Fin 5):
    let n:=(2 ^ i.val+2 ^ j.val) % 256
    n+6<K2 ri \/K2 ri+5<n:=by
  have hi:=NL i
  have hj:=NL j
  obtain ⟨lo,up,MG,_⟩:=MT ri
  dsimp only
  omega
private theorem Nn (i j k:Fin 9) (ri:Fin 5)
    (lo:K2 ri<=(2 ^ i.val+2 ^ j.val+2 ^ k.val) % 256)
    (up:(2 ^ i.val+2 ^ j.val+2 ^ k.val) % 256<=K2 ri+5):
    8<=2 ^ i.val/\ 2 ^ i.val<=128/\ 8∣2 ^ i.val:=by
  have O1:=Po j k ri
  dsimp only at O1
  have low:=(MT ri).1
  rcases Pq i with e|e|e
  . omega
  . omega
  . exact e
private theorem Tq (i:Fin 8) (j:Fin 9) (k:Fin 8) (ri:Fin 5):
    let n:ℕ:=2 ^ i.val+2 ^ j.val+2 ^ k.val
    K2 ri<=n % 256 ->n % 256<=K2 ri+5 ->n=K2 ri:=by
  dsimp only
  intro lo up
  let a:Fin 9:=⟨i.val,by omega⟩
  let b:Fin 9:=⟨k.val,by omega⟩
  have h1:=Nn a j b ri lo up
  have h2:=Nn j a b ri (by dsimp [a,b];omega) (by dsimp [a,b];omega)
  have h3:=Nn b j a ri (by dsimp [a,b];omega) (by dsimp [a,b];omega)
  dsimp [a,b] at h1 h2 h3
  have hw:=MT ri
  omega
private theorem Pn (ri:Fin 5) (s:Fin 6)
    (i:Fin 8) (j:Fin 9) (k:Fin 8) (d:ℕ) (hd:d<=s.val)
    (he:(2 ^ i.val+2 ^ j.val+2 ^ k.val+d) % 256=K2 ri+s.val):
    2 ^ i.val+2 ^ j.val+2 ^ k.val=K2 ri/\ d=s.val:=by
 have hn:=Tq i j k ri
 dsimp only at hn
 have h:=hn (by omega) (by omega)
 exact ⟨h,by omega⟩
private theorem Td:
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 9,∀ d:Fin 9,
      (2 ^ i.val+d.val) % 256 ≠ K2 ri+s.val:=by
  intro ri s i d he
  have Abb:=NL i
  have BPj:=(MT ri).1
  omega
private theorem Te:
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 9,∀ j:Fin 9,∀ d:Fin 7,
      (2 ^ i.val+2 ^ j.val+d.val) % 256 ≠ K2 ri+s.val:=by
  intro ri s i j d he
  have h:=Po i j ri
  have BPj:=(MT ri).1
  dsimp only at h
  omega
private theorem N8:
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 8,∀ j:Fin 9,∀ k:Fin 8,∀ d:Fin 5,
      d.val<=2*(s.val/2) ->
      (2 ^ i.val+2 ^ j.val+2 ^ k.val+d.val) % 256=K2 ri+s.val ->
      2 ^ i.val+2 ^ j.val+2 ^ k.val=K2 ri/\ d.val=s.val:=by
  intro ri s i j k d hd he
  exact Pn ri s i j k d.val (by omega) he
private theorem TT:
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 8,∀ j:Fin 6,∀ k:Fin 7,∀ d:Fin 6,
      d.val<=s.val ->
      (2 ^ i.val+2 ^ j.val+2 ^ k.val+d.val) % 256=K2 ri+s.val ->
      2 ^ i.val+2 ^ j.val+2 ^ k.val=K2 ri/\ d.val=s.val:=by
  intro ri s i j k d hd he
  exact Pn ri s i ⟨j.val,by omega⟩ ⟨k.val,by omega⟩ d.val hd he
private def A0c (k:ℕ):List BF64:=
  [K3 BY2 2 k,K3 BVA 1 k,K3 BVA 0 k,K3 ABx 0 k,K3 BY2 1 k,K3 BY2 0 k]
private def K5:List (List BF64):=
  [A0c 7,A0c 6,A0c 5,A0c 4,A0c 3]
private def Lg:List (List BF64):=
  [[HE 11505016776773372928,HE 17318444194596744157,HE 7968672016282537728,HE 7602845888783158483,HE 14970473565799850328],
   [HE 11660082982419109909,HE 3145943754223331218,HE 16818345838598588387,HE 10450197977568002544,HE 8718300045226564631],
   [HE 16058703907403370653,HE 13314968869046433339,HE 12464755568145814947,HE 10147079445089888849,HE 7049090694118044215],
   [HE 9277517483453235892,HE 1513320363311812493,HE 9853781809440652911,HE 9311152928785330136,HE 17264336481825457770],
   [HE 17131402051399544219,HE 543872736230188397,HE 17255639088319293823,HE 12888289392710786383,HE 10103485037401142516]]
private def K4:List BF64:=
  [HE 17104541956494579945,HE 987040169234610725,HE 17365624989232508239,
   HE 2148142692749721718,HE 4195241168797977147]
private def Lq (v:List BF64):List BF64:=
  List.ofFn (fun j:Fin 6=>
    ∑ i:Fin 5,pI v i.val*pI (K5.getD i.val []) j.val)
private theorem Sq:Lq (Lg.getD 0 [])=[1,0,0,0,0,pI K4 0]:=by decide+kernel
private theorem Su:Lq (Lg.getD 1 [])=[0,1,0,0,0,pI K4 1]:=by decide+kernel
private theorem Sz:Lq (Lg.getD 2 [])=[0,0,1,0,0,pI K4 2]:=by decide+kernel
private theorem T2:Lq (Lg.getD 3 [])=[0,0,0,1,0,pI K4 3]:=by decide+kernel
private theorem T4:Lq (Lg.getD 4 [])=[0,0,0,0,1,pI K4 4]:=by decide+kernel
private theorem TH:
    pI K4 1*pI K4 4 ^ 2*pI K4 2 ^ 4+
    pI K4 1 ^ 3*1 ^ 4+
    pI K4 0*pI K4 2 ^ 6 ≠ 0:=by decide+kernel
private theorem Sn:
    K3 BVA 0 7*K3 ABx 0 6+K3 BVA 0 6*K3 ABx 0 7 ≠ 0:=by decide+kernel
private theorem Sm (η:BF64→+*F) (q0 q1 q2 q3 q4 q5:F)
    (h:∀ i:Fin 5,
      q0*η (pI (K5.getD i.val []) 0)+
      q1*η (pI (K5.getD i.val []) 1)+
      q2*η (pI (K5.getD i.val []) 2)+
      q3*η (pI (K5.getD i.val []) 3)+
      q4*η (pI (K5.getD i.val []) 4)+
      q5*η (pI (K5.getD i.val []) 5)=0)
    (syz:q1*q4 ^ 2*q2 ^ 4+q1 ^ 3*q5 ^ 4+q0*q2 ^ 6=0):
    q0=0/\ q1=0/\ q2=0/\ q3=0/\ q4=0/\ q5=0:=by
  have combine (v:List BF64) (b0 b1 b2 b3 b4 b5:BF64)
      (hc:Lq v=[b0,b1,b2,b3,b4,b5]):
      q0*η b0+q1*η b1+q2*η b2+q3*η b3+q4*η b4+q5*η b5=0:=by
    have comb:∑ i:Fin 5,η (pI v i.val)*
        (q0*η (pI (K5.getD i.val []) 0)+
         q1*η (pI (K5.getD i.val []) 1)+
         q2*η (pI (K5.getD i.val []) 2)+
         q3*η (pI (K5.getD i.val []) 3)+
         q4*η (pI (K5.getD i.val []) 4)+
         q5*η (pI (K5.getD i.val []) 5))=0:=by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i,mul_zero]
    have col (j:Fin 6) (bj:BF64) (hj:(Lq v).getD j.val 0=bj):
        ∑ i:Fin 5,η (pI v i.val)*η (pI (K5.getD i.val []) j.val)=η bj:=by
      rw [<-hj]
      unfold Lq
      simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,
        Option.getD_some,map_sum,map_mul]
    have c0:=col 0 b0 (by rw [hc];rfl)
    have c1:=col 1 b1 (by rw [hc];rfl)
    have c2:=col 2 b2 (by rw [hc];rfl)
    have c3:=col 3 b3 (by rw [hc];rfl)
    have c4:=col 4 b4 (by rw [hc];rfl)
    have c5:=col 5 b5 (by rw [hc];rfl)
    rw [<-c0, <-c1, <-c2, <-c3, <-c4, <-c5]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      <-Finset.sum_add_distrib, <-Finset.sum_add_distrib, <-Finset.sum_add_distrib,
      <-Finset.sum_add_distrib, <-Finset.sum_add_distrib]
    refine Eq.trans ?_ comb
    apply Finset.sum_congr rfl
    intro i _
    change q0*(η (pI v i.val)*η (pI (K5.getD i.val []) 0))+
      q1*(η (pI v i.val)*η (pI (K5.getD i.val []) 1))+
      q2*(η (pI v i.val)*η (pI (K5.getD i.val []) 2))+
      q3*(η (pI v i.val)*η (pI (K5.getD i.val []) 3))+
      q4*(η (pI v i.val)*η (pI (K5.getD i.val []) 4))+
      q5*(η (pI v i.val)*η (pI (K5.getD i.val []) 5))=_
    ring
  have e0:q0=η (pI K4 0)*q5:=by
    have:=combine (Lg.getD 0 []) 1 0 0 0 0 (pI K4 0) Sq
    simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this -(η (pI K4 0)*q5)*CharTwo.two_eq_zero (R:=F)
  have e1:q1=η (pI K4 1)*q5:=by
    have:=combine (Lg.getD 1 []) 0 1 0 0 0 (pI K4 1) Su
    simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this -(η (pI K4 1)*q5)*CharTwo.two_eq_zero (R:=F)
  have e2:q2=η (pI K4 2)*q5:=by
    have:=combine (Lg.getD 2 []) 0 0 1 0 0 (pI K4 2) Sz
    simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this -(η (pI K4 2)*q5)*CharTwo.two_eq_zero (R:=F)
  have e3:q3=η (pI K4 3)*q5:=by
    have:=combine (Lg.getD 3 []) 0 0 0 1 0 (pI K4 3) T2
    simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this -(η (pI K4 3)*q5)*CharTwo.two_eq_zero (R:=F)
  have e4:q4=η (pI K4 4)*q5:=by
    have:=combine (Lg.getD 4 []) 0 0 0 0 1 (pI K4 4) T4
    simp only [map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this -(η (pI K4 4)*q5)*CharTwo.two_eq_zero (R:=F)
  rw [e0,e1,e2,e4] at syz
  have fac:q5 ^ 7*η (pI K4 1*pI K4 4 ^ 2*pI K4 2 ^ 4+
      pI K4 1 ^ 3*1 ^ 4+pI K4 0*pI K4 2 ^ 6)=0:=by
    simp only [map_add,map_mul,map_pow,map_one]
    linear_combination syz
  have hnz:η (pI K4 1*pI K4 4 ^ 2*pI K4 2 ^ 4+
      pI K4 1 ^ 3*1 ^ 4+pI K4 0*pI K4 2 ^ 6) ≠ 0:=
    (map_ne_zero η).mpr TH
  have hq5:q5=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp fac).resolve_right hnz)
  simp [e0,e1,e2,e3,e4,hq5]
private def L6:Fin 5 ->ℕ
  | 0=>128 | 1=>64 | 2=>32 | 3=>16 | 4=>8
private theorem TR:
    ∀ ri:Fin 5,∀ d:Fin 3,∀ i:Fin 9,∀ j:Fin 5,
      j.val<=2*d.val ->
      (2 ^ i.val+j.val) % 256=L6 ri+2*d.val ->
      2 ^ i.val=L6 ri/\ j.val=2*d.val:=by
  have dense:∀ r:Fin 5,8<=L6 r/\ 8∣L6 r:=by decide
  intro ri d i j hj he
  obtain ⟨low,div⟩:=dense ri
  have hi:=Pq i
  omega
theorem SHJ (η:BF64→+*F)
    {a2 a1 c0 b2 b1 d0:F[X]}
    (da2:a2.natDegree<=2) (da1:a1.natDegree<=2) (dc0:c0.natDegree<=3)
    (db2:b2.natDegree<=3) (db1:b1.natDegree<=3) (dd0:d0.natDegree<=4)
    (hnz:a2 ≠ 0 \/a1 ≠ 0)
    (rel:let h:=linear η BY2;let y:=linear η BVA;let l:=linear η ABx
      let E:=a2*h ^ 2+a1*h+c0
      let P:=b2*h ^ 2+b1*h+d0
      (b2 ^ 256+l*a2 ^ 256)*(P+y*E) ^ 2+
      (b1 ^ 256+l*a1 ^ 256)*E*(P+y*E)+
      (d0 ^ 256+l*c0 ^ 256)*E ^ 2=0):False:=by
  let h:=linear η BY2
  let y:=linear η BVA
  let l:=linear η ABx
  let E:=a2*h ^ 2+a1*h+c0
  let P:=b2*h ^ 2+b1*h+d0
  have L5:K7 0 5 h:=Lx η BY2 5 (by decide)
  have K6:K7 1 6 (h ^ 2):=Lw L5
  have L7:K7 2 7 (h ^ 4):=N9 L5
  have sy1:K7 0 7 y:=Lx η BVA 7 (by decide)
  have L9:K7 1 8 (y ^ 2):=Lw sy1
  have Kj:K7 0 7 l:=Lx η ABx 7 (by decide)
  have h2F:(2:F[X])=0:=CharTwo.two_eq_zero
  have miss1 {u v P0:F[X]} {lo hi q s D:ℕ} (ri:Fin 5) (hs:s<=5) (hD:D<=8)
      (hhi:hi<=8) (dv:v.natDegree<=D) (hP:K7 lo hi P0):
      (u ^ 256*v*P0).coeff (256*q+(K2 ri+s))=0:=by
    apply MP dv (by fin_cases ri<;>simp [K2]<;>omega)
    intro e d hd he
    obtain ⟨k,_,hkh,rfl⟩:=hP e he
    exact Td ri ⟨s,by omega⟩ ⟨k,by omega⟩ ⟨d,by omega⟩
  have miss2 {u v P1 P2:F[X]} {lo1 hi1 lo2 hi2 q s D:ℕ} (ri:Fin 5) (hs:s<=5) (hD:D<=6)
      (h1:hi1<=8) (h2:hi2<=8) (dv:v.natDegree<=D)
      (hP1:K7 lo1 hi1 P1) (hP2:K7 lo2 hi2 P2):
      (u ^ 256*v*(P1*P2)).coeff (256*q+(K2 ri+s))=0:=by
    apply MP dv (by fin_cases ri<;>simp [K2]<;>omega)
    intro e d hd he
    obtain ⟨e1,e2,he12,hp1,hp2⟩:=factor he
    obtain ⟨k1,_,hk1,rfl⟩:=hP1 e1 hp1
    obtain ⟨k2,_,hk2,rfl⟩:=hP2 e2 hp2
    rw [<-he12]
    exact Te ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨d,by omega⟩
  have MN:
      a2 ^ 256*a2 ^ 2*(l*y ^ 2*h ^ 4)+
      a2 ^ 256*a1 ^ 2*(l*y ^ 2*h ^ 2)+
      a1 ^ 256*a2 ^ 2*(l*y*h ^ 4)+
      a1 ^ 256*a1 ^ 2*(l*y*h ^ 2)+
      a1 ^ 256*(a2*b1+a1*b2)*(l*h*h ^ 2)+
      (a2 ^ 256*c0 ^ 2*(l*y ^ 2)+
       a2 ^ 256*b2 ^ 2*(l*h ^ 4)+
       a2 ^ 256*b1 ^ 2*(l*h ^ 2)+
       a2 ^ 256*d0 ^ 2*l+
       b2 ^ 256*a2 ^ 2*(y ^ 2*h ^ 4)+
       b2 ^ 256*a1 ^ 2*(y ^ 2*h ^ 2)+
       b2 ^ 256*c0 ^ 2*y ^ 2+
       b2 ^ 256*b2 ^ 2*h ^ 4+
       b2 ^ 256*b1 ^ 2*h ^ 2+
       b2 ^ 256*d0 ^ 2+
       a1 ^ 256*c0 ^ 2*(l*y)+
       a1 ^ 256*(a2*b2)*(l*h ^ 4)+
       a1 ^ 256*(a2*d0+a1*b1+c0*b2)*(l*h ^ 2)+
       a1 ^ 256*(a1*d0+c0*b1)*(l*h)+
       a1 ^ 256*(c0*d0)*l+
       b1 ^ 256*a2 ^ 2*(y*h ^ 4)+
       b1 ^ 256*a1 ^ 2*(y*h ^ 2)+
       b1 ^ 256*c0 ^ 2*y+
       b1 ^ 256*(a2*b2)*h ^ 4+
       b1 ^ 256*(a2*b1+a1*b2)*(h*h ^ 2)+
       b1 ^ 256*(a2*d0+a1*b1+c0*b2)*h ^ 2+
       b1 ^ 256*(a1*d0+c0*b1)*h+
       b1 ^ 256*(c0*d0)+
       c0 ^ 256*a2 ^ 2*(l*h ^ 4)+
       c0 ^ 256*a1 ^ 2*(l*h ^ 2)+
       c0 ^ 256*c0 ^ 2*l+
       d0 ^ 256*a2 ^ 2*h ^ 4+
       d0 ^ 256*a1 ^ 2*h ^ 2+
       d0 ^ 256*c0 ^ 2)=0:=by
    have DeV:(P+y*E) ^ 2=P ^ 2+y ^ 2*E ^ 2:=by
      linear_combination (P*y*E)*h2F
    have SS:E ^ 2=a2 ^ 2*h ^ 4+a1 ^ 2*h ^ 2+c0 ^ 2:=by
      unfold E
      linear_combination (a2*a1*h ^ 3+a2*c0*h ^ 2+a1*c0*h)*h2F
    have SW:P ^ 2=b2 ^ 2*h ^ 4+b1 ^ 2*h ^ 2+d0 ^ 2:=by
      unfold P
      linear_combination (b2*b1*h ^ 3+b2*d0*h ^ 2+b1*d0*h)*h2F
    change (b2 ^ 256+l*a2 ^ 256)*(P+y*E) ^ 2+
      (b1 ^ 256+l*a1 ^ 256)*E*(P+y*E)+
      (d0 ^ 256+l*c0 ^ 256)*E ^ 2=0 at rel
    have Drq:(b1 ^ 256+l*a1 ^ 256)*E*(P+y*E)=
        (b1 ^ 256+l*a1 ^ 256)*E*P+(b1 ^ 256+l*a1 ^ 256)*y*E ^ 2:=by ring
    rw [DeV,Drq,SS,SW] at rel
    unfold E P at rel
    linear_combination rel
  have Ln:(a2 ^ 2).natDegree<=4:=by rw [natDegree_pow];omega
  have Mp:(a1 ^ 2).natDegree<=4:=by rw [natDegree_pow];omega
  have L8:(c0 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have N0:(b2 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have Mx:(b1 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have M5:(d0 ^ 2).natDegree<=8:=by rw [natDegree_pow];omega
  have N6:(a2*b2).natDegree<=5:=natDegree_mul_le.trans (by omega)
  have Md:(a2*b1+a1*b2).natDegree<=5:=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have FRF:(a2*d0+a1*b1+c0*b2).natDegree<=6:=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))
  have ABM:(a1*d0+c0*b1).natDegree<=6:=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have MM:(c0*d0).natDegree<=7:=natDegree_mul_le.trans (by omega)
  have step (s:ℕ) (hs:s<=5) (ha2:a2.natDegree<=s/2) (ha1:a1.natDegree<=s/2)
      (h5:(a2*b1+a1*b2).natDegree<=s) (q:ℕ):
      a2.coeff q ^ 256*(a2 ^ 2).coeff s=0/\
      a1.coeff q ^ 256*(a1 ^ 2).coeff s=0/\
      a1.coeff q ^ 256*(a2*b1+a1*b2).coeff s=0:=by
    have P5:(a2 ^ 2).natDegree<=2*(s/2):=by rw [natDegree_pow];omega
    have On:(a1 ^ 2).natDegree<=2*(s/2):=by rw [natDegree_pow];omega
    have hsys (ri:Fin 5):
        (a2.coeff q ^ 256*(a2 ^ 2).coeff s)*η (pI (K9.getD ri.val []) 0)+
        (a2.coeff q ^ 256*(a1 ^ 2).coeff s)*η (pI (K9.getD ri.val []) 1)+
        (a1.coeff q ^ 256*(a2 ^ 2).coeff s)*η (pI (K9.getD ri.val []) 2)+
        (a1.coeff q ^ 256*(a1 ^ 2).coeff s)*η (pI (K9.getD ri.val []) 3)+
        (a1.coeff q ^ 256*(a2*b1+a1*b2).coeff s)*η (pI (K9.getD ri.val []) 4)=0:=by
      have hz:=congrArg (fun f:F[X]=>f.coeff (256*q+(K2 ri+s))) MN
      rw [coeff_zero] at hz
      have K8:K2 ri+s<256:=by fin_cases ri<;>simp [K2]<;>omega
      have sigEven {u v P1 P2 P3:F[X]} {lo1 hi1 lo2 hi2 lo3 hi3:ℕ}
          (dv:v.natDegree<=2*(s/2))
          (h1:hi1<=7) (h2:hi2<=8) (h3:hi3<=7)
          (hP1:K7 lo1 hi1 P1) (hP2:K7 lo2 hi2 P2) (Py:K7 lo3 hi3 P3):
          (u ^ 256*v*(P1*P2*P3)).coeff (256*q+(K2 ri+s))=
            u.coeff q ^ 256*v.coeff s*(P1*P2*P3).coeff (K2 ri):=by
        by_cases hev:s<=2*(s/2)
        . exact LC dv hev K8 (by
            intro e d hd he Axs
            obtain ⟨e12,e3,h123,UJ,h3⟩:=factor he
            obtain ⟨e1,e2,h12',h1,h2⟩:=factor UJ
            obtain ⟨k1,_,hk1,rfl⟩:=hP1 e1 h1
            obtain ⟨k2,_,hk2,rfl⟩:=hP2 e2 h2
            obtain ⟨k3,_,hk3,rfl⟩:=Py e3 h3
            rw [<-h123, <-h12'] at Axs ⊢
            exact N8 ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd Axs)
        . have Ub:v.coeff s=0:=coeff_eq_zero_of_natDegree_lt (by omega)
          rw [Ub,mul_zero,zero_mul]
          apply MP dv K8
          intro e d hd he Axs
          obtain ⟨e12,e3,h123,UJ,h3⟩:=factor he
          obtain ⟨e1,e2,h12',h1,h2⟩:=factor UJ
          obtain ⟨k1,_,hk1,rfl⟩:=hP1 e1 h1
          obtain ⟨k2,_,hk2,rfl⟩:=hP2 e2 h2
          obtain ⟨k3,_,hk3,rfl⟩:=Py e3 h3
          rw [<-h123, <-h12'] at Axs
          have D20:=(N8 ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd Axs).2
          dsimp only at D20
          omega
      have s0:=sigEven (u:=a2) (v:=a2 ^ 2) P5 le_rfl le_rfl le_rfl Kj L9 L7
      have s1:=sigEven (u:=a2) (v:=a1 ^ 2) On le_rfl le_rfl (by decide) Kj L9 K6
      have s2:=sigEven (u:=a1) (v:=a2 ^ 2) P5 le_rfl (by decide) le_rfl Kj sy1 L7
      have s3:=sigEven (u:=a1) (v:=a1 ^ 2) On le_rfl (by decide) (by decide) Kj sy1 K6
      have s4:=LC (u:=a1) (v:=a2*b1+a1*b2) (P:=l*h*h ^ 2)
        (q:=q) (r:=K2 ri) (s:=s) (D:=s) h5 le_rfl K8 (by
          intro e d hd he Axs
          obtain ⟨e12,e3,h123,UJ,h3⟩:=factor he
          obtain ⟨e1,e2,h12',h1,h2⟩:=factor UJ
          obtain ⟨k1,_,hk1,rfl⟩:=Kj e1 h1
          obtain ⟨k2,_,hk2,rfl⟩:=L5 e2 h2
          obtain ⟨k3,_,hk3,rfl⟩:=K6 e3 h3
          rw [<-h123, <-h12'] at Axs ⊢
          exact TT ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd Axs)
      have MZ:(b2 ^ 256*d0 ^ 2).coeff (256*q+(K2 ri+s))=0:=
        LI M5 K8 (by fin_cases ri<;>simp [K2]<;>omega)
      have bg1:(b1 ^ 256*(c0*d0)).coeff (256*q+(K2 ri+s))=0:=
        LI MM K8 (by fin_cases ri<;>simp [K2]<;>omega)
      have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*q+(K2 ri+s))=0:=
        LI L8 K8 (by fin_cases ri<;>simp [K2]<;>omega)
      simp only [coeff_add,s0,s1,s2,s3,s4,MZ,bg1,bg2,
        miss2 ri hs (by decide) (by decide) (by decide) L8 Kj L9,
        miss2 ri hs (by decide) (by decide) (by decide) N0 Kj L7,
        miss2 ri hs (by decide) (by decide) (by decide) Mx Kj K6,
        miss1 ri hs (by decide) (by decide) M5 Kj,
        miss2 ri hs (by decide) (by decide) (by decide) Ln L9 L7,
        miss2 ri hs (by decide) (by decide) (by decide) Mp L9 K6,
        miss1 ri hs (by decide) (by decide) L8 L9,
        miss1 ri hs (by decide) (by decide) N0 L7,
        miss1 ri hs (by decide) (by decide) Mx K6,
        miss2 ri hs (by decide) (by decide) (by decide) L8 Kj sy1,
        miss2 ri hs (by decide) (by decide) (by decide) N6 Kj L7,
        miss2 ri hs (by decide) (by decide) (by decide) FRF Kj K6,
        miss2 ri hs (by decide) (by decide) (by decide) ABM Kj L5,
        miss1 ri hs (by decide) (by decide) MM Kj,
        miss2 ri hs (by decide) (by decide) (by decide) Ln sy1 L7,
        miss2 ri hs (by decide) (by decide) (by decide) Mp sy1 K6,
        miss1 ri hs (by decide) (by decide) L8 sy1,
        miss1 ri hs (by decide) (by decide) N6 L7,
        miss2 ri hs (by decide) (by decide) (by decide) Md L5 K6,
        miss1 ri hs (by decide) (by decide) FRF K6,
        miss1 ri hs (by decide) (by decide) ABM L5,
        miss2 ri hs (by decide) (by decide) (by decide) Ln Kj L7,
        miss2 ri hs (by decide) (by decide) (by decide) Mp Kj K6,
        miss1 ri hs (by decide) (by decide) L8 Kj,
        miss1 ri hs (by decide) (by decide) Ln L7,
        miss1 ri hs (by decide) (by decide) Mp K6,
        add_zero] at hz
      have evalC (a b c:ℕ) (ha:a<b) (hb:b<c) (hr:K2 ri=2 ^ a+2 ^ b+2 ^ c):
          (l*y ^ 2*h ^ 4).coeff (K2 ri)=η (m3 ABx 0 BVA 1 BY2 2 a b c)/\
          (l*y ^ 2*h ^ 2).coeff (K2 ri)=η (m3 ABx 0 BVA 1 BY2 1 a b c)/\
          (l*y*h ^ 4).coeff (K2 ri)=η (m3 ABx 0 BVA 0 BY2 2 a b c)/\
          (l*y*h ^ 2).coeff (K2 ri)=η (m3 ABx 0 BVA 0 BY2 1 a b c)/\
          (l*h*h ^ 2).coeff (K2 ri)=η (m3 ABx 0 BY2 0 BY2 1 a b c):=by
        rw [hr]
        refine ⟨?_,?_,?_,?_,?_⟩
        . simpa [l,y,h] using M8 η ABx 0 7 (by decide) BVA 1 7 (by decide) BY2 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,y,h] using M8 η ABx 0 7 (by decide) BVA 1 7 (by decide) BY2 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,y,h] using M8 η ABx 0 7 (by decide) BVA 0 7 (by decide) BY2 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,y,h] using M8 η ABx 0 7 (by decide) BVA 0 7 (by decide) BY2 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,h] using M8 η ABx 0 7 (by decide) BY2 0 5 (by decide) BY2 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
      fin_cases ri
      . obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 5 6 7 (by decide) (by decide) (by decide)
        simp only [K9,Awc,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 4 6 7 (by decide) (by decide) (by decide)
        simp only [K9,Awc,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 4 5 7 (by decide) (by decide) (by decide)
        simp only [K9,Awc,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 3 6 7 (by decide) (by decide) (by decide)
        simp only [K9,Awc,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=evalC 3 5 7 (by decide) (by decide) (by decide)
        simp only [K9,Awc,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
    exact Q4 η _ _ _ _ _ hsys
  have sq_top (u:F[X]) (d:ℕ) (yF:u.natDegree<=d):(u ^ 2).coeff (2*d)=u.coeff d ^ 2:=by
    have eq:u=∑ n∈u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
    conv_lhs=>rw [eq]
    rw [show (2:ℕ)=2 ^ 1 by decide,sum_pow_char_pow,finsetSum_coeff]
    by_cases hm:d∈u.support
    . rw [Finset.sum_eq_single d]
      . simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm d (2 ^ 1))]
      . intro b _ hb
        simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2 ^ 1 ≠ 2 ^ 1*d by omega)]
      . intro h';exact absurd hm h'
    . rw [Finset.sum_eq_zero]
      . have hz:u.coeff d=0:=notMem_support_iff.mp hm
        rw [hz,zero_pow (by decide:(2:ℕ) ^ 1 ≠ 0)]
      . intro b hb
        have UA:b*2 ^ 1 ≠ 2 ^ 1*d:=fun heq=>hm ((show b=d by omega) ▸ hb)
        simp only [monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg UA]
  have deg_drop (u:F[X]) (d:ℕ) (hd:u.natDegree<=d+1) (hz:u.coeff (d+1)=0):
      u.natDegree<=d:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he:n=d+1
    . rw [he,hz]
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have kill_even (s:ℕ) (hs:s<=5) (ha2:a2.natDegree<=s/2) (ha1:a1.natDegree<=s/2)
      (h5:(a2*b1+a1*b2).natDegree<=s) (hev:2*(s/2)=s):
      a2.coeff (s/2)=0/\ a1.coeff (s/2)=0:=by
    constructor
    . have h:=(step s hs ha2 ha1 h5 (s/2)).1
      have hsq:=sq_top a2 (s/2) ha2
      rw [hev] at hsq
      rw [hsq, <-pow_add] at h
      exact eq_zero_of_pow_eq_zero h
    . have h:=(step s hs ha2 ha1 h5 (s/2)).2.1
      have hsq:=sq_top a1 (s/2) ha1
      rw [hev] at hsq
      rw [hsq, <-pow_add] at h
      exact eq_zero_of_pow_eq_zero h
  by_cases ha1z:a1=0
  .
    subst ha1z
    have Qn:a2 ≠ 0:=hnz.resolve_right (not_not.mpr rfl)
    have kill_a2 (d:ℕ) (hd:d<=2) (AOH:a2.natDegree<=d):a2.coeff d=0:=by
      have hz:=congrArg (fun f:F[X]=>f.coeff (256*d+(K2 0+2*d))) MN
      rw [coeff_zero] at hz
      have K8:K2 0+2*d<256:=by simp [K2];omega
      have S3:(a2 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
      have s0:=LC (u:=a2) (v:=a2 ^ 2) (P:=l*y ^ 2*h ^ 4)
        (q:=d) (r:=K2 0) (s:=2*d) (D:=2*d) S3 le_rfl K8 (by
          intro e j hj he Axs
          obtain ⟨e12,e3,h123,UJ,h3⟩:=factor he
          obtain ⟨e1,e2,h12',h1,h2⟩:=factor UJ
          obtain ⟨k1,_,hk1,rfl⟩:=Kj e1 h1
          obtain ⟨k2,_,hk2,rfl⟩:=L9 e2 h2
          obtain ⟨k3,_,hk3,rfl⟩:=L7 e3 h3
          rw [<-h123, <-h12'] at Axs ⊢
          exact N8 0 ⟨2*d,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨j,by omega⟩ (by dsimp;omega) Axs)
      have MZ:(b2 ^ 256*d0 ^ 2).coeff (256*d+(K2 0+2*d))=0:=
        LI M5 K8 (by simp [K2];omega)
      have bg1:(b1 ^ 256*(c0*d0)).coeff (256*d+(K2 0+2*d))=0:=
        LI MM K8 (by simp [K2];omega)
      have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*d+(K2 0+2*d))=0:=
        LI L8 K8 (by simp [K2];omega)
      have N2:(a2*b1).natDegree<=5:=by simpa only [zero_mul,add_zero] using Md
      have Q3:(a2*d0+c0*b2).natDegree<=6:=by simpa only [zero_mul,add_zero] using FRF
      have Q1:(c0*b1).natDegree<=6:=by simpa only [zero_mul,zero_add] using ABM
      simp only [zero_pow (by decide:(256:ℕ) ≠ 0),zero_pow (by decide:(2:ℕ) ≠ 0),
        zero_mul,mul_zero,zero_add,add_zero,coeff_add,s0,MZ,bg1,bg2,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) L8 Kj L9,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) N0 Kj L7,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) Mx Kj K6,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) M5 Kj,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) Ln L9 L7,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) L8 L9,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) N0 L7,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) Mx K6,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) Ln sy1 L7,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) L8 sy1,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) N6 L7,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) N2 L5 K6,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) Q3 K6,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) Q1 L5,
        miss2 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) Ln Kj L7,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) L8 Kj,
        miss1 (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) Ln L7] at hz
      have Qv:(l*y ^ 2*h ^ 4).coeff (K2 0) ≠ 0:=by
        rw [show K2 0=2 ^ 5+2 ^ 6+2 ^ 7 by decide]
        have:=M8 η ABx 0 7 (by decide) BVA 1 7 (by decide) BY2 2 5 (by decide) (by decide) (by decide) (by decide) (by decide:5<6) (by decide:6<7)
        rw [show l*y ^ 2*h ^ 4=(linear η ABx) ^ (2 ^ 0)*(linear η BVA) ^ (2 ^ 1)*(linear η BY2) ^ (2 ^ 2) by simp [l,y,h],this]
        exact (map_ne_zero η).mpr (by decide+kernel)
      have hsq:a2.coeff d ^ 256*(a2 ^ 2).coeff (2*d)=0:=(mul_eq_zero.mp hz).resolve_right Qv
      rw [sq_top a2 d AOH, <-pow_add] at hsq
      exact eq_zero_of_pow_eq_zero hsq
    have h2:a2.coeff 2=0:=kill_a2 2 (by decide) da2
    have d1:a2.natDegree<=1:=deg_drop a2 1 da2 h2
    have h1:a2.coeff 1=0:=kill_a2 1 (by decide) d1
    have d0':a2.natDegree<=0:=deg_drop a2 0 d1 h1
    have h0:a2.coeff 0=0:=kill_a2 0 (by decide) d0'
    apply Qn
    ext n
    rcases n with _ | _ | _ | n
    . exact h0
    . exact h1
    . exact h2
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have kill_d5 (s:ℕ) (hs:s<=5) (ha2:a2.natDegree<=s/2) (ha1:a1.natDegree<=s/2)
      (h5:(a2*b1+a1*b2).natDegree<=s):(a2*b1+a1*b2).coeff s=0:=by
    have h:=(step s hs ha2 ha1 h5 a1.natDegree).2.2
    have hlc:a1.coeff a1.natDegree ^ 256 ≠ 0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr ha1z)
    exact (mul_eq_zero.mp h).resolve_left hlc
  have k5:=kill_d5 5 (by decide) da2 da1 Md
  have N5:(a2*b1+a1*b2).natDegree<=4:=deg_drop _ 4 Md k5
  obtain ⟨a2_2,a1_2⟩:=kill_even 4 (by decide) da2 da1 N5 rfl
  have k4:=kill_d5 4 (by decide) da2 da1 N5
  have Mr:a2.natDegree<=1:=deg_drop a2 1 da2 a2_2
  have Mo:a1.natDegree<=1:=deg_drop a1 1 da1 a1_2
  have P7:(a2*b1+a1*b2).natDegree<=3:=deg_drop _ 3 N5 k4
  have k3:=kill_d5 3 (by decide) Mr Mo P7
  have N4:(a2*b1+a1*b2).natDegree<=2:=deg_drop _ 2 P7 k3
  obtain ⟨a2_1,a1_1⟩:=kill_even 2 (by decide) Mr Mo N4 rfl
  have k2:=kill_d5 2 (by decide) Mr Mo N4
  have Nt:a2.natDegree<=0:=deg_drop a2 0 Mr a2_1
  have Nr:a1.natDegree<=0:=deg_drop a1 0 Mo a1_1
  have P6:(a2*b1+a1*b2).natDegree<=1:=deg_drop _ 1 N4 k2
  have k1:=kill_d5 1 (by decide) Nt Nr P6
  have N2:(a2*b1+a1*b2).natDegree<=0:=deg_drop _ 0 P6 k1
  obtain ⟨_,a1_0⟩:=kill_even 0 (by decide) Nt Nr N2 rfl
  apply ha1z
  ext n
  rcases n with _ | _ | _ | n
  . exact a1_0
  . exact a1_1
  . exact a1_2
  . exact coeff_eq_zero_of_natDegree_lt (by omega)
theorem Rhk (η:BF64→+*F)
    {c0 b2 b1 d0:F[X]}
    (dc0:c0.natDegree<=2) (db2:b2.natDegree<=2) (db1:b1.natDegree<=2) (dd0:d0.natDegree<=3)
    (hc0:c0 ≠ 0)
    (rel:let h:=linear η BY2;let y:=linear η BVA;let l:=linear η ABx
      let P:=b2*h ^ 2+b1*h+d0
      b2 ^ 256*(P+y*c0) ^ 2+
      b1 ^ 256*c0*(P+y*c0)+
      (d0 ^ 256+l*c0 ^ 256)*c0 ^ 2=0):False:=by
  let h:=linear η BY2
  let y:=linear η BVA
  let l:=linear η ABx
  let P:=b2*h ^ 2+b1*h+d0
  have L5:K7 0 5 h:=Lx η BY2 5 (by decide)
  have K6:K7 1 6 (h ^ 2):=Lw L5
  have L7:K7 2 7 (h ^ 4):=N9 L5
  have sy1:K7 0 7 y:=Lx η BVA 7 (by decide)
  have L9:K7 1 8 (y ^ 2):=Lw sy1
  have Kj:K7 0 7 l:=Lx η ABx 7 (by decide)
  have h2F:(2:F[X])=0:=CharTwo.two_eq_zero
  have MN:
      b2 ^ 256*b2 ^ 2*h ^ 4+
      b2 ^ 256*c0 ^ 2*y ^ 2+
      b1 ^ 256*c0 ^ 2*y+
      c0 ^ 256*c0 ^ 2*l+
      b2 ^ 256*b1 ^ 2*h ^ 2+
      b1 ^ 256*(c0*b2)*h ^ 2+
      b1 ^ 256*(c0*b1)*h+
      (b2 ^ 256*d0 ^ 2+b1 ^ 256*(c0*d0)+d0 ^ 256*c0 ^ 2)=0:=by
    have hsq:(P+y*c0) ^ 2=b2 ^ 2*h ^ 4+b1 ^ 2*h ^ 2+d0 ^ 2+y ^ 2*c0 ^ 2:=by
      unfold P
      linear_combination (b2*b1*h ^ 3+b2*d0*h ^ 2+b1*d0*h+P*y*c0)*h2F
    change b2 ^ 256*(P+y*c0) ^ 2+b1 ^ 256*c0*(P+y*c0)+
      (d0 ^ 256+l*c0 ^ 256)*c0 ^ 2=0 at rel
    rw [hsq] at rel
    unfold P at rel
    linear_combination rel
  have mul_top (u v:F[X]) (d:ℕ) (hu:u.natDegree<=d) (hv:v.natDegree<=d):
      (u*v).coeff (2*d)=u.coeff d*v.coeff d:=by
    rw [coeff_mul,Finset.sum_eq_single (d,d)]
    . rintro ⟨a,b⟩ mem ne
      have hab:a+b=2*d:=Finset.mem_antidiagonal.mp mem
      by_cases ha:a=d
      . have hb:b ≠ d:=fun h=>ne (Prod.ext ha h)
        omega
      . by_cases ha':a<d
        . rw [coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega)),mul_zero]
        . rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega)),zero_mul]
    . intro h';exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h'
  have sq_top (u:F[X]) (d:ℕ) (hd:u.natDegree<=d):(u ^ 2).coeff (2*d)=u.coeff d ^ 2:=by
    rw [_root_.sq,_root_.sq];exact mul_top u u d hd hd
  have deg_drop (u:F[X]) (d:ℕ) (hd:u.natDegree<=d+1) (hz:u.coeff (d+1)=0):
      u.natDegree<=d:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases he:n=d+1
    . rw [he,hz]
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have M5:(d0 ^ 2).natDegree<=6:=by rw [natDegree_pow];omega
  have MM:(c0*d0).natDegree<=5:=natDegree_mul_le.trans (by omega)
  have L8:(c0 ^ 2).natDegree<=4:=by rw [natDegree_pow];omega
  by_cases hb2z:b2=0
  . subst hb2z
    have Q9:(c0*b1).natDegree<=4:=natDegree_mul_le.trans (by omega)
    have GcP (q s:ℕ) (hs:s<=4):c0.coeff q ^ 256*(c0 ^ 2).coeff s=0:=by
      have eqAt (ri:Fin 2):
          (b1.coeff q ^ 256*(c0 ^ 2).coeff s)*y.coeff (if ri=0 then 128 else 64)+
          (c0.coeff q ^ 256*(c0 ^ 2).coeff s)*l.coeff (if ri=0 then 128 else 64)=0:=by
        let r:=if ri=0 then 128 else 64
        have K8:r+s<256:=by fin_cases ri<;>simp [r]<;>omega
        have hz:=congrArg (fun f:F[X]=>f.coeff (256*q+(r+s))) MN
        rw [coeff_zero] at hz
        have Fox {P0:F[X]} (hP:K7 0 7 P0):
            ∀ e j:ℕ,j<=4 ->P0.coeff e ≠ 0 ->(e+j) % 256=r+s ->e=r/\ j=s:=by
          intro e j hj he Axs
          obtain ⟨k,_,hk,rfl⟩:=hP e he
          fin_cases ri
          . change (2 ^ k+j) % 256=128+s at Axs
            change 2 ^ k=128/\ j=s
            interval_cases k<;>omega
          . change (2 ^ k+j) % 256=64+s at Axs
            change 2 ^ k=64/\ j=s
            interval_cases k<;>omega
        have sy:=LC (u:=b1) (v:=c0 ^ 2) (P:=y) (q:=q) L8 hs K8 (Fox sy1)
        have sl:=LC (u:=c0) (v:=c0 ^ 2) (P:=l) (q:=q) L8 hs K8 (Fox Kj)
        have Ug:(b1 ^ 256*(c0*b1)*h).coeff (256*q+(r+s))=0:=by
          apply MP Q9 K8
          intro e j hj he
          obtain ⟨k,_,hk,rfl⟩:=L5 e he
          have:2 ^ k<=32:=Nat.pow_le_pow_right (by decide) hk
          have hlt:2 ^ k+j<256:=by omega
          fin_cases ri
          . change (2 ^ k+j) % 256 ≠ 128+s;rw [Nat.mod_eq_of_lt hlt];omega
          . change (2 ^ k+j) % 256 ≠ 64+s;rw [Nat.mod_eq_of_lt hlt];omega
        have bg1:(b1 ^ 256*(c0*d0)).coeff (256*q+(r+s))=0:=
          LI MM K8 (by fin_cases ri<;>simp [r]<;>omega)
        have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*q+(r+s))=0:=
          LI L8 K8 (by fin_cases ri<;>simp [r]<;>omega)
        simp only [zero_pow (by decide:(256:ℕ) ≠ 0),zero_pow (by decide:(2:ℕ) ≠ 0),
          zero_mul,mul_zero,zero_add,add_zero,coeff_add,sy,sl,Ug,bg1,bg2] at hz
        exact hz
      have e7:=eqAt 0
      have e6:=eqAt 1
      simp only [↓reduceIte,Fin.isValue,Fin.reduceEq] at e7 e6
      have hy7:y.coeff 128=η (K3 BVA 0 7):=by simpa [y] using LL η BVA 0 7
      have Uc:y.coeff 64=η (K3 BVA 0 6):=by simpa [y] using LL η BVA 0 6
      have Ua:l.coeff 128=η (K3 ABx 0 7):=by simpa [l] using LL η ABx 0 7
      have UR:l.coeff 64=η (K3 ABx 0 6):=by simpa [l] using LL η ABx 0 6
      rw [hy7,Ua] at e7
      rw [Uc,UR] at e6
      have QL:(c0.coeff q ^ 256*(c0 ^ 2).coeff s)*
          η (K3 BVA 0 7*K3 ABx 0 6+K3 BVA 0 6*K3 ABx 0 7)=0:=by
        have h2f:(2:F)=0:=CharTwo.two_eq_zero
        simp only [map_add,map_mul]
        linear_combination η (K3 BVA 0 7)*e6 -η (K3 BVA 0 6)*e7+
          (c0.coeff q ^ 256*(c0 ^ 2).coeff s*η (K3 BVA 0 6)*η (K3 ABx 0 7))*h2f
      exact (mul_eq_zero.mp QL).resolve_right ((map_ne_zero η).mpr Sn)
    have c2:c0.coeff 2=0:=by
      have h:=GcP 2 4 (by decide)
      rw [sq_top c0 2 dc0] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 2 ^ 258=0 by linear_combination h)
    have dc1:c0.natDegree<=1:=deg_drop c0 1 dc0 c2
    have c1:c0.coeff 1=0:=by
      have h:=GcP 1 2 (by decide)
      rw [sq_top c0 1 dc1] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 1 ^ 258=0 by linear_combination h)
    have Re:c0.natDegree<=0:=deg_drop c0 0 dc1 c1
    have U6:c0.coeff 0=0:=by
      have h:=GcP 0 0 (by decide)
      rw [sq_top c0 0 Re] at h
      exact eq_zero_of_pow_eq_zero (show c0.coeff 0 ^ 258=0 by linear_combination h)
    apply hc0
    ext n
    rcases n with _ | _ | _ | n
    . exact U6
    . exact c1
    . exact c2
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have stepA (d:ℕ) (hd:d<=2) (hb2:b2.natDegree<=d) (hb1:b1.natDegree<=d)
      (hc:c0.natDegree<=d):
      b2.coeff d=0/\ b1.coeff d=0/\ c0.coeff d=0:=by
    have atQ (q:ℕ):
        b2.coeff q ^ 256*b2.coeff d ^ 2=0/\
        b2.coeff q ^ 256*c0.coeff d ^ 2=0/\
        b1.coeff q ^ 256*c0.coeff d ^ 2=0/\
        c0.coeff q ^ 256*c0.coeff d ^ 2=0/\
        (b2.coeff q ^ 256*b1.coeff d ^ 2+b1.coeff q ^ 256*(c0.coeff d*b2.coeff d))=0/\
        b1.coeff q ^ 256*(c0.coeff d*b1.coeff d)=0:=by
      have hsys (ri:Fin 5):
          (b2.coeff q ^ 256*b2.coeff d ^ 2)*η (pI (K5.getD ri.val []) 0)+
          (b2.coeff q ^ 256*c0.coeff d ^ 2)*η (pI (K5.getD ri.val []) 1)+
          (b1.coeff q ^ 256*c0.coeff d ^ 2)*η (pI (K5.getD ri.val []) 2)+
          (c0.coeff q ^ 256*c0.coeff d ^ 2)*η (pI (K5.getD ri.val []) 3)+
          (b2.coeff q ^ 256*b1.coeff d ^ 2+b1.coeff q ^ 256*(c0.coeff d*b2.coeff d))*
            η (pI (K5.getD ri.val []) 4)+
          (b1.coeff q ^ 256*(c0.coeff d*b1.coeff d))*
            η (pI (K5.getD ri.val []) 5)=0:=by
        have K8:L6 ri+2*d<256:=by fin_cases ri<;>simp [L6]<;>omega
        have hz:=congrArg (fun f:F[X]=>f.coeff (256*q+(L6 ri+2*d))) MN
        rw [coeff_zero] at hz
        have cl {lo hi:ℕ} {P0:F[X]} (hhi:hi<=8) (hP:K7 lo hi P0):
            ∀ e j:ℕ,j<=2*d ->P0.coeff e ≠ 0 ->(e+j) % 256=L6 ri+2*d ->
              e=L6 ri/\ j=2*d:=by
          intro e j hj he Axs
          obtain ⟨k,_,hk,rfl⟩:=hP e he
          exact TR ri ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨j,by omega⟩ hj Axs
        have Rd:(b2 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have RK:(b1 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have N7:(c0 ^ 2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have Rh:(c0*b2).natDegree<=2*d:=natDegree_mul_le.trans (by omega)
        have Rf:(c0*b1).natDegree<=2*d:=natDegree_mul_le.trans (by omega)
        have s0:=LC (u:=b2) (v:=b2 ^ 2) (P:=h ^ 4) (q:=q) Rd le_rfl K8 (cl (by decide) L7)
        have s1:=LC (u:=b2) (v:=c0 ^ 2) (P:=y ^ 2) (q:=q) N7 le_rfl K8 (cl (by decide) L9)
        have s2:=LC (u:=b1) (v:=c0 ^ 2) (P:=y) (q:=q) N7 le_rfl K8 (cl (by decide) sy1)
        have s3:=LC (u:=c0) (v:=c0 ^ 2) (P:=l) (q:=q) N7 le_rfl K8 (cl (by decide) Kj)
        have Ud:=LC (u:=b2) (v:=b1 ^ 2) (P:=h ^ 2) (q:=q) RK le_rfl K8 (cl (by decide) K6)
        have Ue:=LC (u:=b1) (v:=c0*b2) (P:=h ^ 2) (q:=q) Rh le_rfl K8 (cl (by decide) K6)
        have s5:=LC (u:=b1) (v:=c0*b1) (P:=h) (q:=q) Rf le_rfl K8 (cl (by decide) L5)
        have MZ:(b2 ^ 256*d0 ^ 2).coeff (256*q+(L6 ri+2*d))=0:=
          LI M5 K8 (by fin_cases ri<;>simp [L6]<;>omega)
        have bg1:(b1 ^ 256*(c0*d0)).coeff (256*q+(L6 ri+2*d))=0:=
          LI MM K8 (by fin_cases ri<;>simp [L6]<;>omega)
        have bg2:(d0 ^ 256*c0 ^ 2).coeff (256*q+(L6 ri+2*d))=0:=
          LI L8 K8 (by fin_cases ri<;>simp [L6]<;>omega)
        simp only [coeff_add,s0,s1,s2,s3,Ud,Ue,s5,MZ,bg1,bg2,add_zero,
          sq_top b2 d hb2,sq_top b1 d hb1,sq_top c0 d hc,
          mul_top c0 b2 d hc hb2,mul_top c0 b1 d hc hb1] at hz
        have eval6 (k:ℕ) (hr:L6 ri=2 ^ k):
            (h ^ 4).coeff (L6 ri)=η (K3 BY2 2 k)/\
            (y ^ 2).coeff (L6 ri)=η (K3 BVA 1 k)/\
            y.coeff (L6 ri)=η (K3 BVA 0 k)/\
            l.coeff (L6 ri)=η (K3 ABx 0 k)/\
            (h ^ 2).coeff (L6 ri)=η (K3 BY2 1 k)/\
            h.coeff (L6 ri)=η (K3 BY2 0 k):=by
          rw [hr]
          refine ⟨?_,?_,?_,?_,?_,?_⟩
          . simpa [h] using LL η BY2 2 k
          . simpa [y] using LL η BVA 1 k
          . simpa [y] using LL η BVA 0 k
          . simpa [l] using LL η ABx 0 k
          . simpa [h] using LL η BY2 1 k
          . simpa [h] using LL η BY2 0 k
        fin_cases ri
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 7 (by decide)
          simp only [K5,A0c,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 6 (by decide)
          simp only [K5,A0c,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 5 (by decide)
          simp only [K5,A0c,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 4 (by decide)
          simp only [K5,A0c,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=eval6 3 (by decide)
          simp only [K5,A0c,pI,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
      have syz:
          (b2.coeff q ^ 256*c0.coeff d ^ 2)*
            (b2.coeff q ^ 256*b1.coeff d ^ 2+b1.coeff q ^ 256*(c0.coeff d*b2.coeff d)) ^ 2*
            (b1.coeff q ^ 256*c0.coeff d ^ 2) ^ 4+
          (b2.coeff q ^ 256*c0.coeff d ^ 2) ^ 3*
            (b1.coeff q ^ 256*(c0.coeff d*b1.coeff d)) ^ 4+
          (b2.coeff q ^ 256*b2.coeff d ^ 2)*
            (b1.coeff q ^ 256*c0.coeff d ^ 2) ^ 6=0:=by
        have h2:(2:F)=0:=CharTwo.two_eq_zero
        linear_combination
          (b2.coeff q ^ 256*b1.coeff d ^ 2*b1.coeff q ^ 256*c0.coeff d*b2.coeff d*
            b2.coeff q ^ 256*c0.coeff d ^ 2*(b1.coeff q ^ 256*c0.coeff d ^ 2) ^ 4+
           b2.coeff q ^ 768*b1.coeff q ^ 1024*b1.coeff d ^ 4*c0.coeff d ^ 10+
           b2.coeff q ^ 256*b1.coeff q ^ 1536*b2.coeff d ^ 2*c0.coeff d ^ 12)*h2
      exact Sm η _ _ _ _ _ _ hsys syz
    have P8:b2.coeff d=0:=by
      have h:=(atQ d).1
      rw [<-pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have Rv:c0.coeff d=0:=by
      have h:=(atQ d).2.2.2.1
      rw [<-pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have Rt:b1.coeff d=0:=by
      have h:=(atQ b2.natDegree).2.2.2.2.1
      rw [P8,mul_zero,mul_zero,add_zero] at h
      have hlc:b2.coeff b2.natDegree ^ 256 ≠ 0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb2z)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left hlc)
    exact ⟨P8,Rt,Rv⟩
  obtain ⟨b2_2,b1_2,c0_2⟩:=stepA 2 (by decide) db2 db1 dc0
  have O0:=deg_drop b2 1 db2 b2_2
  have Nz:=deg_drop b1 1 db1 b1_2
  have O2:=deg_drop c0 1 dc0 c0_2
  obtain ⟨b2_1,b1_1,c0_1⟩:=stepA 1 (by decide) O0 Nz O2
  have Q7:=deg_drop b2 0 O0 b2_1
  have Q6:=deg_drop b1 0 Nz b1_1
  have Q8:=deg_drop c0 0 O2 c0_1
  obtain ⟨_,_,c0_0⟩:=stepA 0 (by decide) Q7 Q6 Q8
  apply hc0
  ext n
  rcases n with _ | _ | _ | n
  . exact c0_0
  . exact c0_1
  . exact c0_2
  . exact coeff_eq_zero_of_natDegree_lt (by omega)
end BitHelpers
end uADQ
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
