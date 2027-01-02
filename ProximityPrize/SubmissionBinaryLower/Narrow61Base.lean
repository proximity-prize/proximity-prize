import ProximityPrize.SubmissionBinaryLower.NarrowStart67
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq
open scoped BigOperators Classical
noncomputable section
section RectAndAxis61
variable {F:Type} [Field F]{S:Source F}{P D:ℕ}{h l p:F[X]}
private theorem l8o{m:ℕ}(b:h≠0)(v:Fin (m+1)->F[X])
    (cap : ∀ i,(v i).natDegree < h.natDegree)(z:(∑ i,h^i.val*v i)=0) :
    ∀ i,v i=0:=by
  intro i
  by_contra f
  have n:(Finset.univ.filter (fun j=>v j≠0)).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩
  obtain⟨j,hj,mx⟩ := Finset.exists_max_image _ (fun t=>t.val) n
  have c:v j≠0:=(Finset.mem_filter.mp hj).2
  have a:=natDegree_mul (pow_ne_zero j.val b) c
  rw [natDegree_pow] at a
  have e:=congrArg (fun q:F[X]=>q.coeff (h^j.val*v j).natDegree) z
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single j] at e
  · exact(leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ b) c)) (by
      rwa [coeff_natDegree] at e)
  · intro k _ g
    by_cases d:v k=0
    ·rw [d,mul_zero,coeff_zero]
    have p:=mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
    have l:k.val+1<=j.val:=by have o:k.val≠j.val:=fun t=>g (Fin.ext t);omega
    have t:=Nat.mul_le_mul_right h.natDegree l
    rw [add_mul,one_mul] at t
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    rw [natDegree_pow,a]
    have:=cap k
    omega
  ·simp
theorem Frame.u4e(f:Frame S P D h l p)(m:h.natDegree=D)(_hp:0 < D)(c:ℕ)
    (b:max S.e.natDegree p.natDegree<=c) :
    GQ S 1 0 c (1:F[X])/\GQ S 1 0 c h:=by
  have d:GQ S 1 0 c (1:F[X]):=by
    refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans b), ?_⟩
    intro R _ _ σ x y nil a j k
    rw [map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
  have g:GQ S 1 0 c h:=by
    refine⟨OX S.e*C h-OX p, ?_, ?_⟩
    · apply(natDegree_sub_le _ _).trans
      apply le_trans _ b
      apply max_le_max _ (aev p)
      exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
    intro R _ _ σ x y nil a j k
    rw [f.ej,eval₂_add,eval₂_mul] at a
    simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
    change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
    rw [f.high R σ x y]
    linear_combination a
  exact⟨d,g⟩
theorem Frame.mjN(f:Frame S P D h l p)(s:h.natDegree=D)
  (m n k c r M:ℕ)(I:max S.e.natDegree p.natDegree<=c)
  (dk:k < D)(du:m*D+k < S.U.natDegree)
  (H:0 < r)(Q:r<=P)(x:m*D+n*S.U.natDegree+k < (M+1)*r)
  (d:(m*c+k+1)*r < (m+1)*(n+1)*(k+1)):Pb S M:=by
 have N:h≠0:=by intro z;rw [z,natDegree_zero] at s;omega
 obtain⟨e0,e1⟩ := f.u4e s (by omega) c I
 obtain⟨_,_,pu,pv⟩ := f.pack (le_refl _)
 have K:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw [natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let B (z:Fin (n+1)×Fin (m+1)×Fin (k+1)):F[X] :=
  h^z.2.1.val*Polynomial.X^z.2.2.val*S.U^z.1.val*v^(n-z.1.val)
 have pk (z):GQ S m (n*S.ℓ) (m*c+k) (B z):=by
  have T:GQ S m 0 (m*c) (h^z.2.1.val):=by
   have q:=(e0.pow (m-z.2.1.val)).mul (e1.pow z.2.1.val)
   have O:z.2.1.val<=m:=by omega
   simp only[one_pow,one_mul,mul_one,mul_zero,zero_add] at q
   rw [<- add_mul,Nat.sub_add_cancel O] at q
   exact q
  have V:GQ S m 0 (m*c+k) (h^z.2.1.val*Polynomial.X^z.2.2.val) :=
   (T.shift z.2.2.val).raise (by omega)
  have u:=(V.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw [<- add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z):(B z).natDegree<=m*D+n*S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw [add_assoc]
  have d1:(h^z.2.1.val*Polynomial.X^z.2.2.val).natDegree<=m*D+k:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,s,natDegree_X_pow]
   exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (by omega)
  have d2:(S.U^z.1.val).natDegree+(v^(n-z.1.val)).natDegree<=n*S.U.natDegree:=by
   rw [natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ K))
   rw [<- add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
  omega
 have G (w:Fin (n+1)×Fin (m+1)×Fin (k+1)->F)(ne:w≠0) :
   (∑ z,C (w z)*B z)≠0:=by
  let b (j:Fin (n+1))(i:Fin (m+1)):F[X]:=row (fun t=>w (j,i,t))
  let W (j:Fin (n+1)):F[X] := ∑ i:Fin (m+1),h^i.val*b j i
  have J (j):(W j).natDegree < S.U.natDegree:=by
   apply lt_of_le_of_lt _ du
   apply natDegree_sum_le_of_forall_le
   intro i _
   apply natDegree_mul_le.trans
   rw [natDegree_pow,s]
   exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (arF _)
  have y (j)(hdv:S.U∣W j):W j=0:=by
   by_contra E
   exact(not_le_of_gt (J j)) (natDegree_le_of_dvd hdv E)
  intro zero
  have rev:(∑ j:Fin (n+1),W (Fin.rev j)*v^j.val*S.U^(n-j.val)) =
    ∑ j:Fin (n+1),W j*S.U^j.val*v^(n-j.val):=by
   rw [<- Equiv.sum_comp (Fin.revPerm)]
   apply Finset.sum_congr rfl
   intro j _
   simp only[Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev,Nat.add_sub_add_right]
   have L:j.val<=n:=by omega
   rw [Nat.sub_sub_self L]
   ring
  have o:(∑ j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw [<- zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw [Finset.sum_mul,Finset.sum_mul,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   unfold b row
   rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  rw [<- rev] at o
  have A:=uk4.b2b f.un f.redU n (fun j=>W (Fin.rev j))
   (fun j=>y (Fin.rev j)) o
  have zW : ∀ j,W j=0:=fun j=>by simpa [Fin.rev_rev] using A (Fin.rev j)
  apply ne
  funext ⟨j,i,t⟩
  have zi:=l8o N (b j) (fun a=>(arF _).trans_lt (by rwa [s])) (zW j) i
  exact row_zero _ zi t
 have R:(m*c+k+1)*r < Fintype.card (Fin (n+1)×Fin (m+1)×Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin]
  have:=d
  nlinarith
 obtain⟨g,gn,dg,w⟩ := atq S B m (n*S.ℓ) (m*c+k) r _ pk top G
  (by rwa [f.len]) R
 exact⟨r,H,g,gn,dg.trans_lt x,w⟩
end RectAndAxis61
namespace fll
variable {F:Type} [Field F]
def avi:List BF64 :=
 [iU 90132330843689587,iU 10350846048616532803,iU 6408802207450598605,
  iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,
  iU 6610380169721169096,iU 7445710693482303179]
def ard:List BF64 :=
 [iU 9365273550423700524,iU 12196315139988160447,iU 4351768033929145628,
  iU 13314419174675038603,iU 17020920402517488704,1]
theorem fv6[CharP F 2](η:BF64 →+* F) :
  linear η FY=linear η avi+(linear η ard)^256:=by
 have h:FY=plus avi (shift 8 ard):=by decide+kernel
 rw [show (256:ℕ)=2^8 by decide,ujc,h]
 unfold linear
 rw [afO]
section BitHelpers
variable [CharP F 2]
private def aHm(b a:ℕ)(f:F[X]):Prop :=
 ∀ n:ℕ,f.coeff n≠0 -> ∃ k:ℕ,b<=k/\k<=a/\n=2^k
private theorem factor{p q:F[X]}{m:ℕ}(h:(p*q).coeff m≠0) :
  ∃ i j:ℕ,i+j=m/\p.coeff i≠0/\q.coeff j≠0:=by
 rw [coeff_mul] at h
 obtain⟨⟨i,j⟩,mem,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
 exact⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private theorem hzK(η:BF64 →+* F)(xs:List BF64) :
  (linear η xs).coeff 0=0:=by
 have b : ∀ (c:List BF64)(q:F[X]),q.coeff 0=0 ->
   (Fq.leval (C.comp η) c q).coeff 0=0:=by
  intro c
  induction c with
  | nil=>intro q _;simp [Fq.leval]
  | cons a as iha =>
   intro q d
   rw [Fq.leval,coeff_add,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
   simp only[RingHom.comp_apply,coeff_C_zero,d,mul_zero,zero_add]
   exact iha (q^2) (by rw [_root_.sq,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,d,mul_zero])
 exact b xs Polynomial.X (by simp)
private theorem u7f(η:BF64 →+* F)(xs:List BF64)(b:ℕ)(f:xs.length<=b+1) :
  aHm 0 b (linear η xs):=by
 intro n e
 have a:n<=2^b:=(le_natDegree_of_ne_zero e).trans (ujC η xs b f)
 have c:0 < n:=by
  by_contra! h
  have g:n=0:=by omega
  subst g
  exact e (hzK η xs)
 obtain⟨k,hk⟩ := ueW η xs n c e
 have d:k<=b:=(Nat.pow_le_pow_iff_right (by decide:1 < (2:ℕ))).mp (hk ▸ a)
 exact⟨k,Nat.zero_le k,d,hk⟩
private theorem ccc{b a:ℕ}{f:F[X]}(c:aHm b a f) :
  aHm (b+1) (a+1) (f^2):=by
 intro n d
 obtain⟨j,hj,hc⟩ := uiL f 1 n (by simpa using d)
 obtain⟨k,hlo,hhi,rfl⟩ := c j hc
 refine⟨k+1,by omega,by omega, ?_⟩
 rw [pow_succ',Nat.mul_comm]
 simpa using hj
private theorem ftI{b a:ℕ}{f:F[X]}(c:aHm b a f) :
  aHm (b+2) (a+2) (f^4):=by
 have h:=ccc (ccc c)
 rwa [<- pow_mul] at h
private theorem lKC(u:F[X])(q:ℕ) :
    (u^256).coeff (256*q)=u.coeff q^256:=by
  have c:u = ∑ n∈u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
  conv_lhs=>rw [c]
  rw [show (256:ℕ)=2^8 by decide,sum_pow_char_pow,finsetSum_coeff]
  by_cases a:q∈u.support
  · rw [Finset.sum_eq_single q]
    ·simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm q (2^8))]
    · intro b _ hbq
      simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2^8≠2^8*q by omega)]
    ·intro h;exact absurd a h
  · rw [Finset.sum_eq_zero]
    · have e:u.coeff q=0:=notMem_support_iff.mp a
      rw [e,zero_pow (by decide:(2:ℕ)^8≠0)]
    · intro b d
      have hbq:b≠q:=fun h=>a (h ▸ d)
      simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2^8≠2^8*q by omega)]
private theorem lKD{u v:F[X]}{n:ℕ}
  (b:(u^256*v).coeff n≠0) :
  ∃ k j:ℕ,256*k+j=n/\u.coeff k≠0/\v.coeff j≠0:=by
 obtain⟨a,j,e,ha,hj⟩ := factor b
 obtain⟨k,hk,huk⟩ := uiL u 8 a (by simpa using ha)
 exact⟨k,j,by norm_num at hk;omega,huk,hj⟩
private theorem uwf{u v P:F[X]}{q r s D:ℕ}
    (p:v.natDegree<=D)(A:s<=D)(x:r+s < 256)
    (c : ∀ e d:ℕ,d<=D->P.coeff e≠0->(e+d) % 256=r+s->e=r/\d=s) :
    (u^256*v*P).coeff (256*q+(r+s))=u.coeff q^256*v.coeff s*P.coeff r:=by
  rw [mul_assoc,coeff_mul]
  rw [Finset.sum_eq_single (256*q,r+s)]
  · rw [lKC,coeff_mul,Finset.sum_eq_single (s,r)]
    ·ring
    · rintro⟨d,e⟩ mem ne
      have j:d+e=r+s:=Finset.mem_antidiagonal.mp mem
      by_cases g:v.coeff d=0
      ·rw [g,zero_mul]
      by_cases f:P.coeff e=0
      ·rw [f,mul_zero]
      have o:d<=D:=(le_natDegree_of_ne_zero g).trans p
      obtain⟨rfl,rfl⟩ := c e d o f (by rw [add_comm,j,Nat.mod_eq_of_lt x])
      exact absurd rfl ne
    ·intro h;exact absurd (Finset.mem_antidiagonal.mpr (add_comm s r)) h
  · rintro⟨a,b⟩ mem ne
    have z:a+b=256*q+(r+s):=Finset.mem_antidiagonal.mp mem
    by_cases t:(u^256).coeff a=0
    ·rw [t,zero_mul]
    by_cases w:(v*P).coeff b=0
    ·rw [w,mul_zero]
    obtain⟨m,hm,_⟩ := uiL u 8 a (by simpa using t)
    obtain⟨d,e,j,g,f⟩ := factor w
    have o:d<=D:=(le_natDegree_of_ne_zero g).trans p
    have k:(e+d) % 256=r+s:=by
      have y:a=256*m:=by norm_num at hm;omega
      have:b % 256=(r+s) % 256:=by omega
      rw [Nat.mod_eq_of_lt x] at this
      rwa [add_comm,j]
    obtain⟨her,hds⟩ := c e d o f k
    have n:b=r+s:=by omega
    have l:a=256*q:=by omega
    exact absurd (Prod.ext l n) ne
  ·intro h;exact absurd (Finset.mem_antidiagonal.mpr (rfl:256*q+(r+s)=256*q+(r+s))) h
private theorem dg6{u v P:F[X]}{q r s D:ℕ}
  (g:v.natDegree<=D)(j:r+s < 256)
  (c : ∀ e d:ℕ,d<=D->P.coeff e≠0->(e+d) % 256≠r+s) :
  (u^256*v*P).coeff (256*q+(r+s))=0:=by
 rw [mul_assoc]
 by_contra f
 obtain⟨k,b,e,_,hb⟩ := lKD f
 obtain⟨d,ep,hde,hvd,hpe⟩ := factor hb
 have h:d<=D:=(le_natDegree_of_ne_zero hvd).trans g
 have a:(ep+d) % 256=r+s:=by
  have:b % 256=(r+s) % 256:=by omega
  rw [Nat.mod_eq_of_lt j] at this
  rwa [add_comm,hde]
 exact c ep d h hpe a
private theorem uxx{u v:F[X]}{q r s D:ℕ}
    (b:v.natDegree<=D)(j:r+s < 256)(g:D < r+s) :
    (u^256*v).coeff (256*q+(r+s))=0:=by
  have h:=dg6 (u:=u) (v:=v) (P:=1) (q:=q) (r:=r) (s:=s)
    (D:=D) b j (by
      intro e d k c
      have f:e=0:=by
        by_contra a
        exact c (by simp [coeff_one,a])
      subst f;omega)
  simpa using h
private def cAt(xs:List BF64)(sh:ℕ)(k:ℕ):BF64 :=
 if k < sh then 0 else Ts.a2i (Gg xs (k-sh)) sh
private theorem uyz(η:BF64 →+* F)(xs:List BF64)(sh k:ℕ) :
    ((linear η xs)^(2^sh)).coeff (2^k)=η (cAt xs sh k):=by
  let p:=linear η xs
  have l:p = ∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
  change (p^(2^sh)).coeff (2^k)=_
  conv_lhs=>rw [l]
  rw [sum_pow_char_pow,finsetSum_coeff]
  unfold cAt
  by_cases h:k < sh
  · rw [if_pos h,map_zero]
    apply Finset.sum_eq_zero
    intro n r
    have f:0 < n:=by
      by_contra! s
      have g:n=0:=by omega
      subst g
      exact(mem_support_iff.mp r) (hzK η xs)
    have q:2^k < 2^sh:=Nat.pow_lt_pow_right (by decide:1 < 2) h
    have o:2^sh<=n*2^sh:=Nat.le_mul_of_pos_left _ f
    simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show n*2^sh≠2^k by omega)]
  · rw [if_neg h,Ts.ctf,map_pow]
    have c:2^(k-sh)*2^sh=2^k:=by rw [<- pow_add,Nat.sub_add_cancel (by omega)]
    by_cases a:2^(k-sh)∈p.support
    · rw [Finset.sum_eq_single (2^(k-sh))]
      ·simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos c,p,uek]
      · intro b _ j
        have e:b*2^sh≠2^k:=fun d =>
          j (Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2^sh) (d.trans c.symm))
        simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg e]
      ·intro m;exact absurd a m
    · rw [Finset.sum_eq_zero]
      · have g:p.coeff (2^(k-sh))=0:=notMem_support_iff.mp a
        simp only[p,uek] at g
        rw [g,zero_pow (by positivity)]
      · intro b j
        have e:b*2^sh≠2^k:=fun d =>
          a ((Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2^sh) (d.trans c.symm)) ▸ j)
        simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg e]
private theorem mgx{p q r:F[X]}{wf hi1 wg W wh wa:ℕ}
    (hp:aHm wf hi1 p)(hq:aHm wg W q)(hr:aHm wh wa r)
    {a b c:ℕ}(m:a < b)(L:b < c) :
    (p*q*r).coeff (2^a+2^b+2^c) =
      (p.coeff (2^a)*q.coeff (2^b)+p.coeff (2^b)*q.coeff (2^a))*r.coeff (2^c) +
      (p.coeff (2^a)*q.coeff (2^c)+p.coeff (2^c)*q.coeff (2^a))*r.coeff (2^b) +
      (p.coeff (2^b)*q.coeff (2^c)+p.coeff (2^c)*q.coeff (2^b))*r.coeff (2^a):=by
  have d : ∀ x y u v:ℕ,x < y->2^u+2^v=2^x+2^y ->
      (u=x/\v=y)\/(u=y/\v=x):=by
    intro x y u v l huv
    have M:max u v=y:=by
      have U:y<=max u v:=by
        by_contra! wd
        have hu:2^u<=2^(y-1):=Nat.pow_le_pow_right (by decide) (by omega)
        have hv:2^v<=2^(y-1):=Nat.pow_le_pow_right (by decide) (by omega)
        have:2^y=2*2^(y-1):=by
          conv_lhs=>rw [<- Nat.sub_add_cancel (by omega:1<=y),pow_succ']
        have:0 < 2^x:=by positivity
        omega
      have B:max u v<=y:=by
        by_contra! V
        have E:2^(y+1)<=2^max u v:=Nat.pow_le_pow_right (by decide) (by omega)
        have wj:2^max u v<=2^u+2^v:=by
          rcases le_total u v with h | h<;>simp [max_eq_left,max_eq_right,h]
        have ws:2^x < 2^y:=Nat.pow_lt_pow_right (by decide) l
        have:2^(y+1)=2*2^y:=by rw [pow_succ']
        omega
      omega
    rcases le_total u v with h | h
    · rw [max_eq_right h] at M;subst M
      have Q:2^u=2^x:=by omega
      exact .inl ⟨Nat.pow_right_injective (by decide:1 < 2) Q,rfl⟩
    · rw [max_eq_left h] at M;subst M
      have R:2^v=2^x:=by omega
      exact .inr ⟨rfl,Nat.pow_right_injective (by decide:1 < 2) R⟩
  have g : ∀ i j k:ℕ,2^i+2^j+2^k=2^a+2^b+2^c ->
      (i=a/\j=b/\k=c)\/(i=b/\j=a/\k=c) \/
      (i=a/\j=c/\k=b)\/(i=c/\j=a/\k=b) \/
      (i=b/\j=c/\k=a)\/(i=c/\j=b/\k=a):=by
    intro i j k t
    have wl:max i (max j k)=c:=by
      have wu (x:ℕ)(hx:x < c):2^x<=2^(c-1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have U:c<=max i (max j k):=by
        by_contra! wd
        have hi1:i<=c-1:=by omega
        have wb:j<=c-1:=by omega
        have wc:k<=c-1:=by omega
        have hc:2^c=2*2^(c-1):=by
          conv_lhs=>rw [<- Nat.sub_add_cancel (by omega:1<=c),pow_succ']
        have G:2^(c-1)=2*2^(c-2):=by
          conv_lhs=>rw [show c-1=(c-2)+1 by omega,pow_succ']
        have e : ∀ x:ℕ,2^x≠2^a+2^b:=by
          intro x hx
          have wm:2^a < 2^b:=Nat.pow_lt_pow_right (by decide) m
          have wt:b < x:=by
            by_contra! B
            have:2^x<=2^b:=Nat.pow_le_pow_right (by decide) B
            have:0 < 2^a:=by positivity
            omega
          have:2^(b+1)<=2^x:=Nat.pow_le_pow_right (by decide) (by omega)
          have:2^(b+1)=2*2^b:=by rw [pow_succ']
          omega
        by_cases C:i=c-1/\j=c-1
        ·rw [C.1,C.2] at t;exact e k (by omega)
        by_cases D:i=c-1/\k=c-1
        ·rw [D.1,D.2] at t;exact e j (by omega)
        by_cases h3:j=c-1/\k=c-1
        ·rw [h3.1,h3.2] at t;exact e i (by omega)
        have s:2^i+2^j+2^k<=2^c:=by
          have A (u v w:ℕ)(hu:u<=c-1)(hv:v<=c-2)(hw:w<=c-2) :
              2^u+2^v+2^w<=2^c:=by
            have:=Nat.pow_le_pow_right (by decide:1<=2) hu
            have:=Nat.pow_le_pow_right (by decide:1<=2) hv
            have:=Nat.pow_le_pow_right (by decide:1<=2) hw
            linarith only[hc,G, ‹2^u<=2^(c-1)›, ‹2^v<=2^(c-2)›, ‹2^w<=2^(c-2)›]
          by_cases wq:i=c-1
          ·exact A i j k hi1 (by omega) (by omega)
          by_cases wr:j=c-1
          ·have:=A j i k wb (by omega) (by omega);omega
          ·have:=A k i j wc (by omega) (by omega);omega
        have n:0 < 2^a:=by positivity
        have o:0 < 2^b:=by positivity
        linarith only[t,s,n,o]
      have B:max i (max j k)<=c:=by
        by_contra! V
        have E:2^(c+1)<=2^max i (max j k) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have wk:2^max i (max j k)<=2^i+2^j+2^k:=by
          rcases le_total i (max j k) with C | C
          · rw [max_eq_right C]
            rcases le_total j k with D | D
            ·rw [max_eq_right D];exact Nat.le_add_left _ _
            ·rw [max_eq_left D];exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
          ·rw [max_eq_left C];exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have wn:2^a < 2^b:=Nat.pow_lt_pow_right (by decide) m
        have wp:2^(c+1)=2*2^c:=by rw [pow_succ']
        have wo:2^a+2^b < 2^c:=by
          have:2^b<=2^(c-1):=Nat.pow_le_pow_right (by decide) (by omega)
          have:2^c=2*2^(c-1):=by
            conv_lhs=>rw [<- Nat.sub_add_cancel (by omega:1<=c),pow_succ']
          omega
        omega
      omega
    by_cases hk:k=c
    · subst hk
      rcases d a b i j m (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
    by_cases hj:j=c
    · subst hj
      rcases d a b i k m (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
    have hi:i=c:=by omega
    subst hi
    rcases d a b j k m (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
  let S:Finset (ℕ×ℕ):={(2^a+2^b,2^c),(2^a+2^c,2^b),(2^b+2^c,2^a)}
  have wi:S⊆Finset.antidiagonal (2^a+2^b+2^c):=by
    intro z I
    simp only[S,Finset.mem_insert,Finset.mem_singleton] at I
    rcases I with rfl | rfl | rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only<;>omega
  have f (x y:ℕ)(l:x < y) :
      (p*q).coeff (2^x+2^y)=p.coeff (2^x)*q.coeff (2^y)+p.coeff (2^y)*q.coeff (2^x):=by
    let T:Finset (ℕ×ℕ):={(2^x,2^y),(2^y,2^x)}
    have K:T⊆Finset.antidiagonal (2^x+2^y):=by
      intro z I
      simp only[T,Finset.mem_insert,Finset.mem_singleton] at I
      rcases I with rfl | rfl<;>apply Finset.mem_antidiagonal.mpr<;>dsimp only<;>omega
    rw [coeff_mul, <- Finset.sum_subset K]
    · have we:(2:ℕ)^x≠2^y:=(Nat.pow_lt_pow_right (by decide) l).ne
      simp [T,we]
    · rintro⟨u,v⟩ mem out
      have huv:u+v=2^x+2^y:=Finset.mem_antidiagonal.mp mem
      simp only[T,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
      by_contra J
      obtain⟨i,_,_,rfl⟩ := hp u (left_ne_zero_of_mul J)
      obtain⟨j,_,_,rfl⟩ := hq v (right_ne_zero_of_mul J)
      rcases d x y i j l huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      ·exact out (.inl ⟨rfl,rfl⟩)
      ·exact out (.inr ⟨rfl,rfl⟩)
  rw [coeff_mul, <- Finset.sum_subset wi]
  · have N:(2:ℕ)^a+2^b≠2^a+2^c:=by
      have:=Nat.pow_lt_pow_right (by decide:1 < 2) L;omega
    have O:(2:ℕ)^a+2^b≠2^b+2^c:=by
      have:=Nat.pow_lt_pow_right (by decide:1 < 2) (m.trans L);omega
    have P:(2:ℕ)^a+2^c≠2^b+2^c:=by
      have:=Nat.pow_lt_pow_right (by decide:1 < 2) m;omega
    simp only[S,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      N,O,P,false_and,or_self,not_false_eq_true,Finset.sum_singleton]
    rw [f a b m,f a c (m.trans L),f b c L]
    ring
  · rintro⟨u,v⟩ mem out
    have huv:u+v=2^a+2^b+2^c:=Finset.mem_antidiagonal.mp mem
    simp only[S,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
    by_contra J
    obtain⟨x,y,l,hx,hy⟩ := factor (left_ne_zero_of_mul J)
    obtain⟨i,_,_,rfl⟩ := hp x hx
    obtain⟨j,_,_,rfl⟩ := hq y hy
    obtain⟨k,_,_,rfl⟩ := hr v (right_ne_zero_of_mul J)
    have H:2^i+2^j+2^k=2^a+2^b+2^c:=by omega
    rcases g i j k H with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    ·exact out (.inl ⟨by omega,rfl⟩)
    ·exact out (.inl ⟨by omega,rfl⟩)
    ·exact out (.inr (.inl ⟨by omega,rfl⟩))
    ·exact out (.inr (.inl ⟨by omega,rfl⟩))
    ·exact out (.inr (.inr ⟨by omega,rfl⟩))
    ·exact out (.inr (.inr ⟨by omega,rfl⟩))
private def m3(f:List BF64)(d:ℕ)(g:List BF64)(e:ℕ)
  (j:List BF64)(h:ℕ)(a b c:ℕ):BF64 :=
 Ts.apU (Ts.apU (cAt f d a) (cAt g e b)+Ts.apU (cAt f d b) (cAt g e a)) (cAt j h c) +
 Ts.apU (Ts.apU (cAt f d a) (cAt g e c)+Ts.apU (cAt f d c) (cAt g e a)) (cAt j h b) +
 Ts.apU (Ts.apU (cAt f d b) (cAt g e c)+Ts.apU (cAt f d c) (cAt g e b)) (cAt j h a)
private theorem cLW(η:BF64 →+* F)
  (j:List BF64)(f m:ℕ)(s:j.length<=m+1)
  (k:List BF64)(g n:ℕ)(t:k.length<=n+1)
  (l:List BF64)(h o:ℕ)(u:l.length<=o+1)
  (p:f<=2)(q:g<=2)(r:h<=2)
  {a b c:ℕ}(v:a < b)(w:b < c) :
  ((linear η j)^(2^f)*(linear η k)^(2^g)*(linear η l)^(2^h)).coeff
   (2^a+2^b+2^c)=η (m3 j f k g l h a b c):=by
 have d (xs:List BF64)(sh hi:ℕ)(hl:xs.length<=hi+1)(hsh:sh<=2) :
   aHm sh (hi+sh) ((linear η xs)^(2^sh)):=by
  have e:=u7f η xs hi hl
  interval_cases sh
  ·simpa using e
  ·simpa using ccc e
  ·simpa using ftI e
 rw [mgx (d j f m s p) (d k g n t q)
  (d l h o u r) v w]
 simp only[uyz,m3,Ts.aqJ,map_add,map_mul]
private def aCo(a b c:ℕ):List BF64 :=
 [m3 Ih 0 avi 1 ard 2 a b c,
  m3 Ih 0 avi 1 ard 1 a b c,
  m3 Ih 0 avi 0 ard 2 a b c,
  m3 Ih 0 avi 0 ard 1 a b c,
  m3 Ih 0 ard 0 ard 1 a b c]
private def bEE:List (List BF64) :=
 [aCo 5 6 7,aCo 4 6 7,aCo 4 5 7,aCo 3 6 7,aCo 3 5 7]
private def aUP:List (List BF64) :=
 [[iU 17981327709310801675,iU 10860746975255001683,iU 2467365657768250588,iU 14245394665647951996,iU 2627256842609167987],
  [iU 8569781839716332905,iU 1923338351089063684,iU 10296696799321740836,iU 16101398541510223878,iU 6786915853112576317],
  [iU 52993721671861217,iU 5490524166086057814,iU 17998204396763348914,iU 16643023753330029467,iU 10553930090156689874],
  [iU 1582620185576901168,iU 1635579004745799451,iU 3180911736771265093,iU 6848429881245020608,iU 6273752858810063653],
  [iU 10648086750315822701,iU 17183855332270087462,iU 13408673982000296204,iU 13076122765716379177,iU 15084765336755889196]]
private theorem iWX:bEE=aUP:=by decide+kernel
private def hyJ:List BF64 :=
 [iU 2766782908488194472,iU 4996257441767376419,iU 1497832288131543609,iU 10210815654308734616,iU 3132232426705442836]
private def hyK:List BF64 :=
 [iU 5844952066999373899,iU 2639307455967139970,iU 4118573422198086002,iU 12845074370936924841,iU 15693949636383653629]
private def hyL:List BF64 :=
 [iU 4838483714056839030,iU 1902061068131175622,iU 5347996088619925015,iU 8430610341997764968,iU 3508821424207969727]
private def bmd(M:List (List BF64))(v:List BF64)(j:ℕ):BF64 :=
 Ts.apU (Gg v 0) (Gg (M.getD 0 []) j) +
 Ts.apU (Gg v 1) (Gg (M.getD 1 []) j) +
 Ts.apU (Gg v 2) (Gg (M.getD 2 []) j) +
 Ts.apU (Gg v 3) (Gg (M.getD 3 []) j) +
 Ts.apU (Gg v 4) (Gg (M.getD 4 []) j)
private theorem bx8(η:BF64 →+* F)(M:List (List BF64))(v:List BF64)(j:ℕ) :
  ∑ i:Fin 5,η (Gg v i.val)*η (Gg (M.getD i.val []) j) =
   η (bmd M v j):=by
 simp only[bmd,Fin.sum_univ_five,Ts.aqJ,map_add,map_mul]
 rfl
private def dgV(v:List BF64):List BF64 :=
 [bmd aUP v 0,bmd aUP v 1,bmd aUP v 2,bmd aUP v 3,bmd aUP v 4]
private theorem llO:dgV hyJ=[1,0,0,0,0]:=by decide+kernel
private theorem llP:dgV hyK=[0,0,0,1,0]:=by decide+kernel
private theorem llQ:dgV hyL=[0,0,0,0,1]:=by decide+kernel
private theorem jcm(η:BF64 →+* F)(x0 x1 x2 x3 x4:F)
    (h : ∀ i:Fin 5,
      x0*η (Gg (bEE.getD i.val []) 0) +
      x1*η (Gg (bEE.getD i.val []) 1) +
      x2*η (Gg (bEE.getD i.val []) 2) +
      x3*η (Gg (bEE.getD i.val []) 3) +
      x4*η (Gg (bEE.getD i.val []) 4)=0) :
    x0=0/\x3=0/\x4=0:=by
  rw [iWX] at h
  have a (v:List BF64)(b0 b1 b2 b3 b4:BF64)
      (hc:dgV v=[b0,b1,b2,b3,b4]) :
      x0*η b0+x1*η b1+x2*η b2+x3*η b3+x4*η b4=0:=by
    have b : ∑ i:Fin 5,η (Gg v i.val) *
        (x0*η (Gg (aUP.getD i.val []) 0) +
         x1*η (Gg (aUP.getD i.val []) 1) +
         x2*η (Gg (aUP.getD i.val []) 2) +
         x3*η (Gg (aUP.getD i.val []) 3) +
         x4*η (Gg (aUP.getD i.val []) 4))=0:=by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i,mul_zero]
    simp only[dgV,List.cons.injEq,and_true] at hc
    have c:=(bx8 η aUP v 0).trans (congrArg η hc.1)
    have d:=(bx8 η aUP v 1).trans (congrArg η hc.2.1)
    have e:=(bx8 η aUP v 2).trans (congrArg η hc.2.2.1)
    have f:=(bx8 η aUP v 3).trans (congrArg η hc.2.2.2.1)
    have g:=(bx8 η aUP v 4).trans (congrArg η hc.2.2.2.2)
    rw [<- c, <- d, <- e, <- f, <- g]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      <- Finset.sum_add_distrib, <- Finset.sum_add_distrib, <- Finset.sum_add_distrib, <- Finset.sum_add_distrib]
    refine Eq.trans ?_ b
    apply Finset.sum_congr rfl
    intro i _
    change x0*(η (Gg v i.val)*η (Gg (aUP.getD i.val []) 0)) +
      x1*(η (Gg v i.val)*η (Gg (aUP.getD i.val []) 1)) +
      x2*(η (Gg v i.val)*η (Gg (aUP.getD i.val []) 2)) +
      x3*(η (Gg v i.val)*η (Gg (aUP.getD i.val []) 3)) +
      x4*(η (Gg v i.val)*η (Gg (aUP.getD i.val []) 4))=_
    ring
  refine⟨?_, ?_, ?_⟩
  ·have:=a hyJ 1 0 0 0 0 llO;simpa using this
  ·have:=a hyK 0 0 0 1 0 llP;simpa using this
  ·have:=a hyL 0 0 0 0 1 llQ;simpa using this
private def rs5:Fin 5->ℕ
 | 0=>224 | 1=>208 | 2=>176 | 3=>200 | 4=>168
private theorem ft0 :
 ∀ i:Fin 9,2^i.val=256\/2^i.val=128\/2^i.val=64\/(1<=2^i.val/\2^i.val<=32):=by decide
private theorem hBI :
 ∀ i:Fin 9,2^i.val=256\/(1<=2^i.val/\2^i.val<=4)\/(8<=2^i.val/\2^i.val<=128/\8∣2^i.val):=by decide
private theorem di4 :
 ∀ r:Fin 5,168<=rs5 r/\rs5 r<=224/\(rs5 r<=176\/200<=rs5 r)/\8∣rs5 r:=by decide
private theorem hBH(i j:Fin 9)(a:Fin 5) :
  let n:=(2^i.val+2^j.val) % 256
  n+6 < rs5 a\/rs5 a+5 < n:=by
 have b:=ft0 i
 have c:=ft0 j
 obtain⟨lo,up,jS,_⟩ := di4 a
 dsimp only
 omega
private theorem ft1(i j k:Fin 9)(a:Fin 5)
  (d:rs5 a<=(2^i.val+2^j.val+2^k.val) % 256)
  (f:(2^i.val+2^j.val+2^k.val) % 256<=rs5 a+5) :
  8<=2^i.val/\2^i.val<=128/\8∣2^i.val:=by
 have b:=hBH j k a
 dsimp only at b
 have c:=(di4 a).1
 rcases hBI i with e|e|e
 ·omega
 ·omega
 ·exact e
private theorem l4G(i:Fin 8)(j:Fin 9)(k:Fin 8)(c:Fin 5) :
  let n:ℕ:=2^i.val+2^j.val+2^k.val
  rs5 c<=n % 256->n % 256<=rs5 c+5->n=rs5 c:=by
 dsimp only
 intro g h
 let a:Fin 9:=⟨i.val,by omega⟩
 let b:Fin 9:=⟨k.val,by omega⟩
 have d:=ft1 a j b c g h
 have e:=ft1 j a b c (by dsimp [a,b];omega) (by dsimp [a,b];omega)
 have f:=ft1 b j a c (by dsimp [a,b];omega) (by dsimp [a,b];omega)
 dsimp [a,b] at d e f
 have l:=di4 c
 omega
private theorem hBG(a:Fin 5)(s:Fin 6)
  (i:Fin 8)(j:Fin 9)(k:Fin 8)(d:ℕ)(c:d<=s.val)
  (e:(2^i.val+2^j.val+2^k.val+d) % 256=rs5 a+s.val) :
  2^i.val+2^j.val+2^k.val=rs5 a/\d=s.val:=by
 have b:=l4G i j k a
 dsimp only at b
 have h:=b (by omega) (by omega)
 exact⟨h,by omega⟩
private theorem ln8 :
  ∀ a:Fin 5, ∀ s:Fin 6, ∀ i:Fin 9, ∀ d:Fin 9,
   (2^i.val+d.val) % 256≠rs5 a+s.val:=by
 intro a s i d e
 have b:=ft0 i
 have c:=(di4 a).1
 omega
private theorem ln9 :
  ∀ a:Fin 5, ∀ s:Fin 6, ∀ i:Fin 9, ∀ j:Fin 9, ∀ d:Fin 7,
   (2^i.val+2^j.val+d.val) % 256≠rs5 a+s.val:=by
 intro a s i j d c
 have h:=hBH i j a
 have b:=(di4 a).1
 dsimp only at h
 omega
private theorem fnL :
  ∀ a:Fin 5, ∀ s:Fin 6, ∀ i:Fin 8, ∀ j:Fin 9, ∀ k:Fin 8, ∀ d:Fin 5,
   d.val<=2*(s.val/2) ->
   (2^i.val+2^j.val+2^k.val+d.val) % 256=rs5 a+s.val ->
   2^i.val+2^j.val+2^k.val=rs5 a/\d.val=s.val:=by
 intro a s i j k d c b
 exact hBG a s i j k d.val (by omega) b
private theorem ln7 :
  ∀ a:Fin 5, ∀ s:Fin 6, ∀ i:Fin 8, ∀ j:Fin 6, ∀ k:Fin 7, ∀ d:Fin 6,
   d.val<=s.val ->
   (2^i.val+2^j.val+2^k.val+d.val) % 256=rs5 a+s.val ->
   2^i.val+2^j.val+2^k.val=rs5 a/\d.val=s.val:=by
 intro a s i j k d b c
 exact hBG a s i ⟨j.val,by omega⟩ ⟨k.val,by omega⟩ d.val b c
private def aK1(k:ℕ):List BF64 :=
 [cAt ard 2 k,cAt avi 1 k,cAt avi 0 k,cAt Ih 0 k,cAt ard 1 k,cAt ard 0 k]
private def a2P:List (List BF64) :=
 [aK1 7,aK1 6,aK1 5,aK1 4,aK1 3]
private def aNc:List (List BF64) :=
 [[1,iU 16764069514853605424,iU 7445710693482303179,iU 2627256842609167987,0,0],
  [iU 17727181491632236913,iU 8108592117424070881,iU 6610380169721169096,iU 12386826283731707369,1,0],
  [iU 17961042017278059423,iU 3163616784797158899,iU 4073375863315135197,iU 9920348466408400594,iU 5720810528518376241,1],
  [iU 10182419844843396460,iU 6499741950313146293,iU 3108625154537852106,iU 6318006798845402184,iU 11585076597524068211,iU 17020920402517488704],
  [iU 12254737762656960975,iU 12520946048692256141,iU 1394355242559128147,iU 6599959795977431681,iU 6999958194050891920,iU 13314419174675038603]]
private theorem iNv:a2P=aNc:=by decide+kernel
private def bI3:List (List BF64) :=
 [[iU 11505016776773372928,iU 17318444194596744157,iU 7968672016282537728,iU 7602845888783158483,iU 14970473565799850328],
  [iU 11660082982419109909,iU 3145943754223331218,iU 16818345838598588387,iU 10450197977568002544,iU 8718300045226564631],
  [iU 16058703907403370653,iU 13314968869046433339,iU 12464755568145814947,iU 10147079445089888849,iU 7049090694118044215],
  [iU 9277517483453235892,iU 1513320363311812493,iU 9853781809440652911,iU 9311152928785330136,iU 17264336481825457770],
  [iU 17131402051399544219,iU 543872736230188397,iU 17255639088319293823,iU 12888289392710786383,iU 10103485037401142516]]
private def ays:List BF64 :=
 [iU 17104541956494579945,iU 987040169234610725,iU 17365624989232508239,
  iU 2148142692749721718,iU 4195241168797977147]
private def u5w(v:List BF64):List BF64 :=
 [bmd aNc v 0,bmd aNc v 1,bmd aNc v 2,
  bmd aNc v 3,bmd aNc v 4,bmd aNc v 5]
private theorem llJ:u5w (bI3.getD 0 [])=[1,0,0,0,0,Gg ays 0]:=by decide+kernel
private theorem llK:u5w (bI3.getD 1 [])=[0,1,0,0,0,Gg ays 1]:=by decide+kernel
private theorem llL:u5w (bI3.getD 2 [])=[0,0,1,0,0,Gg ays 2]:=by decide+kernel
private theorem llM:u5w (bI3.getD 3 [])=[0,0,0,1,0,Gg ays 3]:=by decide+kernel
private theorem llN:u5w (bI3.getD 4 [])=[0,0,0,0,1,Gg ays 4]:=by decide+kernel
private def fO5(f e g h:BF64):BF64 :=
 let a:=Ts.aNs g
 let b:=Ts.aNs a
 let d:=Ts.apU b a
 let c:=Ts.apU (Ts.aNs e) e
 Ts.apU (Ts.apU e (Ts.aNs h)) b+c+Ts.apU f d
private theorem imQ(c a b d:BF64) :
  a*d^2*b^4+a^3*1^4+c*b^6=fO5 c a b d:=by
 simp only[fO5,Ts.aqJ,Ts.bGb]
 ring
private theorem llR :
  Gg ays 1*Gg ays 4^2*Gg ays 2^4 +
  Gg ays 1^3*1^4 +
  Gg ays 0*Gg ays 2^6≠0:=by
 rw [imQ]
 decide+kernel
private theorem llI :
  cAt avi 0 7*cAt Ih 0 6+cAt avi 0 6*cAt Ih 0 7≠0:=by
 rw [<- Ts.aqJ, <- Ts.aqJ]
 decide+kernel
private theorem leI(η:BF64 →+* F)(e c d g f b:F)
    (h : ∀ i:Fin 5,
      e*η (Gg (a2P.getD i.val []) 0) +
      c*η (Gg (a2P.getD i.val []) 1) +
      d*η (Gg (a2P.getD i.val []) 2) +
      g*η (Gg (a2P.getD i.val []) 3) +
      f*η (Gg (a2P.getD i.val []) 4) +
      b*η (Gg (a2P.getD i.val []) 5)=0)
    (k:c*f^2*d^4+c^3*b^4+e*d^6=0) :
    e=0/\c=0/\d=0/\g=0/\f=0/\b=0:=by
  rw [iNv] at h
  have a (v:List BF64)(b0 b1 b2 b3 b4 b5:BF64)
      (hc:u5w v=[b0,b1,b2,b3,b4,b5]) :
      e*η b0+c*η b1+d*η b2+g*η b3+f*η b4+b*η b5=0:=by
    have j : ∑ i:Fin 5,η (Gg v i.val) *
        (e*η (Gg (aNc.getD i.val []) 0) +
         c*η (Gg (aNc.getD i.val []) 1) +
         d*η (Gg (aNc.getD i.val []) 2) +
         g*η (Gg (aNc.getD i.val []) 3) +
         f*η (Gg (aNc.getD i.val []) 4) +
         b*η (Gg (aNc.getD i.val []) 5))=0:=by
      apply Finset.sum_eq_zero
      intro i _
      rw [h i,mul_zero]
    simp only[u5w,List.cons.injEq,and_true] at hc
    have s:=(bx8 η aNc v 0).trans (congrArg η hc.1)
    have t:=(bx8 η aNc v 1).trans (congrArg η hc.2.1)
    have u:=(bx8 η aNc v 2).trans (congrArg η hc.2.2.1)
    have w:=(bx8 η aNc v 3).trans (congrArg η hc.2.2.2.1)
    have x:=(bx8 η aNc v 4).trans (congrArg η hc.2.2.2.2.1)
    have y:=(bx8 η aNc v 5).trans (congrArg η hc.2.2.2.2.2)
    rw [<- s, <- t, <- u, <- w, <- x, <- y]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      <- Finset.sum_add_distrib, <- Finset.sum_add_distrib, <- Finset.sum_add_distrib,
      <- Finset.sum_add_distrib, <- Finset.sum_add_distrib]
    refine Eq.trans ?_ j
    apply Finset.sum_congr rfl
    intro i _
    change e*(η (Gg v i.val)*η (Gg (aNc.getD i.val []) 0)) +
      c*(η (Gg v i.val)*η (Gg (aNc.getD i.val []) 1)) +
      d*(η (Gg v i.val)*η (Gg (aNc.getD i.val []) 2)) +
      g*(η (Gg v i.val)*η (Gg (aNc.getD i.val []) 3)) +
      f*(η (Gg v i.val)*η (Gg (aNc.getD i.val []) 4)) +
      b*(η (Gg v i.val)*η (Gg (aNc.getD i.val []) 5))=_
    ring
  have o:e=η (Gg ays 0)*b:=by
    have:=a (bI3.getD 0 []) 1 0 0 0 0 (Gg ays 0) llJ
    simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this-(η (Gg ays 0)*b)*CharTwo.two_eq_zero (R:=F)
  have p:c=η (Gg ays 1)*b:=by
    have:=a (bI3.getD 1 []) 0 1 0 0 0 (Gg ays 1) llK
    simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this-(η (Gg ays 1)*b)*CharTwo.two_eq_zero (R:=F)
  have q:d=η (Gg ays 2)*b:=by
    have:=a (bI3.getD 2 []) 0 0 1 0 0 (Gg ays 2) llL
    simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this-(η (Gg ays 2)*b)*CharTwo.two_eq_zero (R:=F)
  have z:g=η (Gg ays 3)*b:=by
    have:=a (bI3.getD 3 []) 0 0 0 1 0 (Gg ays 3) llM
    simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this-(η (Gg ays 3)*b)*CharTwo.two_eq_zero (R:=F)
  have r:f=η (Gg ays 4)*b:=by
    have:=a (bI3.getD 4 []) 0 0 0 0 1 (Gg ays 4) llN
    simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this
    linear_combination this-(η (Gg ays 4)*b)*CharTwo.two_eq_zero (R:=F)
  rw [o,p,q,r] at k
  have l:b^7*η (Gg ays 1*Gg ays 4^2*Gg ays 2^4 +
      Gg ays 1^3*1^4+Gg ays 0*Gg ays 2^6)=0:=by
    simp only[map_add,map_mul,map_pow,map_one]
    linear_combination k
  have m:η (Gg ays 1*Gg ays 4^2*Gg ays 2^4 +
      Gg ays 1^3*1^4+Gg ays 0*Gg ays 2^6)≠0 :=
    (map_ne_zero η).mpr llR
  have n:b=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp l).resolve_right m)
  simp [o,p,q,z,r,n]
private def rs6:Fin 5->ℕ
 | 0=>128 | 1=>64 | 2=>32 | 3=>16 | 4=>8
private theorem ln6 :
  ∀ b:Fin 5, ∀ d:Fin 3, ∀ i:Fin 9, ∀ j:Fin 5,
   j.val<=2*d.val ->
   (2^i.val+j.val) % 256=rs6 b+2*d.val ->
   2^i.val=rs6 b/\j.val=2*d.val:=by
 have a : ∀ r:Fin 5,8<=rs6 r/\8∣rs6 r:=by decide
 intro b d i j f c
 obtain⟨low,div⟩ := a b
 have e:=hBI i
 omega
private theorem esM(u:F[X])(d:ℕ)(_hd:u.natDegree<=d) :
    (u^2).coeff (2*d)=u.coeff d^2:=by
  have f:u = ∑ n∈u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
  conv_lhs=>rw [f]
  rw [show (2:ℕ)=2^1 by decide,sum_pow_char_pow,finsetSum_coeff]
  by_cases a:d∈u.support
  · rw [Finset.sum_eq_single d]
    ·simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm d (2^1))]
    · intro b _ e
      simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b*2^1≠2^1*d by omega)]
    ·intro g;exact absurd a g
  · rw [Finset.sum_eq_zero]
    · have j:u.coeff d=0:=notMem_support_iff.mp a
      rw [j,zero_pow (by decide:(2:ℕ)^1≠0)]
    · intro b e
      have c:b*2^1≠2^1*d:=fun h=>a ((show b=d by omega) ▸ e)
      simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg c]
private theorem byL(u:F[X])(d:ℕ)(c:u.natDegree<=d+1)(b:u.coeff (d+1)=0) :
  u.natDegree<=d:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n e
 by_cases a:n=d+1
 ·rw [a,b]
 ·exact coeff_eq_zero_of_natDegree_lt (by omega)
private theorem iCu{b a d e c d0 h y l:F[X]}
    (f :
      (e^256+l*b^256)*((e*h^2+c*h+d0)+y*(b*h^2+a*h+d))^2 +
      (c^256+l*a^256)*(b*h^2+a*h+d)*((e*h^2+c*h+d0)+y*(b*h^2+a*h+d)) +
      (d0^256+l*d^256)*(b*h^2+a*h+d)^2=0) :
    b^256*b^2*(l*y^2*h^4) +
    b^256*a^2*(l*y^2*h^2) +
    a^256*b^2*(l*y*h^4) +
    a^256*a^2*(l*y*h^2) +
    a^256*(b*c+a*e)*(l*h*h^2) +
    (b^256*d^2*(l*y^2) +
     b^256*e^2*(l*h^4) +
     b^256*c^2*(l*h^2) +
     b^256*d0^2*l +
     e^256*b^2*(y^2*h^4) +
     e^256*a^2*(y^2*h^2) +
     e^256*d^2*y^2 +
     e^256*e^2*h^4 +
     e^256*c^2*h^2 +
     e^256*d0^2 +
     a^256*d^2*(l*y) +
     a^256*(b*e)*(l*h^4) +
     a^256*(b*d0+a*c+d*e)*(l*h^2) +
     a^256*(a*d0+d*c)*(l*h) +
     a^256*(d*d0)*l +
     c^256*b^2*(y*h^4) +
     c^256*a^2*(y*h^2) +
     c^256*d^2*y +
     c^256*(b*e)*h^4 +
     c^256*(b*c+a*e)*(h*h^2) +
     c^256*(b*d0+a*c+d*e)*h^2 +
     c^256*(a*d0+d*c)*h +
     c^256*(d*d0) +
     d^256*b^2*(l*h^4) +
     d^256*a^2*(l*h^2) +
     d^256*d^2*l +
     d0^256*b^2*h^4 +
     d0^256*a^2*h^2 +
     d0^256*d^2)=0:=by
  have g:(2:F[X])=0:=CharTwo.two_eq_zero
  set E:=b*h^2+a*h+d
  set P:=e*h^2+c*h+d0
  have k:(P+y*E)^2=P^2+y^2*E^2:=by
    linear_combination (P*y*E)*g
  have m:E^2=b^2*h^4+a^2*h^2+d^2:=by
    linear_combination (b*a*h^3+b*d*h^2+a*d*h)*g
  have n:P^2=e^2*h^4+c^2*h^2+d0^2:=by
    linear_combination (e*c*h^3+e*d0*h^2+c*d0*h)*g
  have j:(c^256+l*a^256)*E*(P+y*E) =
      (c^256+l*a^256)*E*P+(c^256+l*a^256)*y*E^2:=by ring
  rw [k,j,m,n] at f
  generalize b^256=A2 at f ⊢;generalize a^256=A1 at f ⊢
  generalize e^256=B2 at f ⊢;generalize c^256=B1 at f ⊢
  generalize d^256=C0 at f ⊢;generalize d0^256=D0 at f ⊢
  linear_combination f
theorem lSQ(η:BF64 →+* F)
    {o p c0 K J d0:F[X]}
    (we:o.natDegree<=2)(wp:p.natDegree<=2)(wJ:c0.natDegree<=3)
    (wI:K.natDegree<=3)(wH:J.natDegree<=3)(wK:d0.natDegree<=4)
    (wF:o≠0\/p≠0)
    (wf:let h:=linear η ard;let y:=linear η avi;let l:=linear η Ih
      let E:=o*h^2+p*h+c0
      let P:=K*h^2+J*h+d0
      (K^256+l*o^256)*(P+y*E)^2 +
      (J^256+l*p^256)*E*(P+y*E) +
      (d0^256+l*c0^256)*E^2=0):False:=by
  change (K^256+linear η Ih*o^256)*((K*linear η ard^2+J*linear η ard+d0)+linear η avi*(o*linear η ard^2+p*linear η ard+c0))^2 +
    (J^256+linear η Ih*p^256)*(o*linear η ard^2+p*linear η ard+c0)*((K*linear η ard^2+J*linear η ard+d0)+linear η avi*(o*linear η ard^2+p*linear η ard+c0)) +
    (d0^256+linear η Ih*c0^256)*(o*linear η ard^2+p*linear η ard+c0)^2=0 at wf
  generalize hh:linear η ard=h at wf
  generalize hy:linear η avi=y at wf
  generalize hl:linear η Ih=l at wf
  have i:aHm 0 5 h:=hh ▸ u7f η ard 5 (by decide)
  have C:aHm 1 6 (h^2):=ccc i
  have z:aHm 2 7 (h^4):=ftI i
  have U:aHm 0 7 y:=hy ▸ u7f η avi 7 (by decide)
  have T:aHm 1 8 (y^2):=ccc U
  have w:aHm 0 7 l:=hl ▸ u7f η Ih 7 (by decide)
  have g {u v P0:F[X]}{lo hi q s D:ℕ}(ri:Fin 5)(hs:s<=5)(hD:D<=8)
      (hhi:hi<=8)(dv:v.natDegree<=D)(hP:aHm lo hi P0) :
      (u^256*v*P0).coeff (256*q+(rs5 ri+s))=0:=by
    apply dg6 dv (by fin_cases ri<;>dsimp only[rs5]<;>omega)
    intro e d hd he
    obtain⟨k,_,hkh,rfl⟩ := hP e he
    exact ln8 ri ⟨s,by omega⟩ ⟨k,by omega⟩ ⟨d,by omega⟩
  have m {u v P1 P2:F[X]}{lo1 hi1 lo2 hi2 q s D:ℕ}(ri:Fin 5)(hs:s<=5)(hD:D<=6)
      (h1:hi1<=8)(h2:hi2<=8)(dv:v.natDegree<=D)
      (hP1:aHm lo1 hi1 P1)(hP2:aHm lo2 hi2 P2) :
      (u^256*v*(P1*P2)).coeff (256*q+(rs5 ri+s))=0:=by
    apply dg6 dv (by fin_cases ri<;>dsimp only[rs5]<;>omega)
    intro e d hd he
    obtain⟨e1,e2,he12,hp1,hp2⟩ := factor he
    obtain⟨k1,_,hk1,rfl⟩ := hP1 e1 hp1
    obtain⟨k2,_,hk2,rfl⟩ := hP2 e2 hp2
    rw [<- he12]
    exact ln9 ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨d,by omega⟩
  have expEq:=iCu wf
  clear wf
  have x:(o^2).natDegree<=4:=by rw [natDegree_pow];omega
  have L:(p^2).natDegree<=4:=by rw [natDegree_pow];omega
  have t:(c0^2).natDegree<=6:=by rw [natDegree_pow];omega
  have N:(K^2).natDegree<=6:=by rw [natDegree_pow];omega
  have M:(J^2).natDegree<=6:=by rw [natDegree_pow];omega
  have O:(d0^2).natDegree<=8:=by rw [natDegree_pow];omega
  have wb:(o*K).natDegree<=5:=natDegree_mul_le.trans (by omega)
  have H:(o*J+p*K).natDegree<=5 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have wd:(o*d0+p*J+c0*K).natDegree<=6 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))
  have wc:(p*d0+c0*J).natDegree<=6 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have wq:(c0*d0).natDegree<=7:=natDegree_mul_le.trans (by omega)
  have wo (s:ℕ)(hs:s<=5)(ha2:o.natDegree<=s/2)(ha1:p.natDegree<=s/2)
      (h5:(o*J+p*K).natDegree<=s)(q:ℕ) :
      o.coeff q^256*(o^2).coeff s=0 /\
      p.coeff q^256*(p^2).coeff s=0 /\
      p.coeff q^256*(o*J+p*K).coeff s=0:=by
    have wn:(o^2).natDegree<=2*(s/2):=by rw [natDegree_pow];omega
    have wl:(p^2).natDegree<=2*(s/2):=by rw [natDegree_pow];omega
    have wC (ri:Fin 5) :
        (o.coeff q^256*(o^2).coeff s)*η (Gg (bEE.getD ri.val []) 0) +
        (o.coeff q^256*(p^2).coeff s)*η (Gg (bEE.getD ri.val []) 1) +
        (p.coeff q^256*(o^2).coeff s)*η (Gg (bEE.getD ri.val []) 2) +
        (p.coeff q^256*(p^2).coeff s)*η (Gg (bEE.getD ri.val []) 3) +
        (p.coeff q^256*(o*J+p*K).coeff s)*η (Gg (bEE.getD ri.val []) 4)=0:=by
      have hz:=congrArg (fun f:F[X]=>f.coeff (256*q+(rs5 ri+s))) expEq
      rw [coeff_zero] at hz
      have R:rs5 ri+s < 256:=by fin_cases ri<;>dsimp only[rs5]<;>omega
      have I {u v P1 P2 P3:F[X]}{lo1 hi1 lo2 hi2 lo3 hi3:ℕ}
          (dv:v.natDegree<=2*(s/2))
          (h1:hi1<=7)(h2:hi2<=8)(h3:hi3<=7)
          (hP1:aHm lo1 hi1 P1)(hP2:aHm lo2 hi2 P2)(hP3:aHm lo3 hi3 P3) :
          (u^256*v*(P1*P2*P3)).coeff (256*q+(rs5 ri+s)) =
            u.coeff q^256*v.coeff s*(P1*P2*P3).coeff (rs5 ri):=by
        by_cases wt:s<=2*(s/2)
        · exact uwf dv wt R (by
            intro e d hd he A
            obtain⟨e12,e3,h123,qG,h3⟩ := factor he
            obtain⟨e1,e2,h12',h1,h2⟩ := factor qG
            obtain⟨k1,_,hk1,rfl⟩ := hP1 e1 h1
            obtain⟨k2,_,hk2,rfl⟩ := hP2 e2 h2
            obtain⟨k3,_,hk3,rfl⟩ := hP3 e3 h3
            rw [<- h123, <- h12'] at A ⊢
            exact fnL ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd A)
        · have wG:v.coeff s=0:=coeff_eq_zero_of_natDegree_lt (by omega)
          rw [wG,mul_zero,zero_mul]
          apply dg6 dv R
          intro e d hd he A
          obtain⟨e12,e3,h123,qG,h3⟩ := factor he
          obtain⟨e1,e2,h12',h1,h2⟩ := factor qG
          obtain⟨k1,_,hk1,rfl⟩ := hP1 e1 h1
          obtain⟨k2,_,hk2,rfl⟩ := hP2 e2 h2
          obtain⟨k3,_,hk3,rfl⟩ := hP3 e3 h3
          rw [<- h123, <- h12'] at A
          have hd_eq:=(fnL ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd A).2
          dsimp only at hd_eq
          omega
      have s0:=I (u:=o) (v:=o^2) wn le_rfl le_rfl le_rfl w T z
      have s1:=I (u:=o) (v:=p^2) wl le_rfl le_rfl (by decide) w T C
      have s2:=I (u:=p) (v:=o^2) wn le_rfl (by decide) le_rfl w U z
      have s3:=I (u:=p) (v:=p^2) wl le_rfl (by decide) (by decide) w U C
      have s4:=uwf (u:=p) (v:=o*J+p*K) (P:=l*h*h^2)
        (q:=q) (r:=rs5 ri) (s:=s) (D:=s) h5 le_rfl R (by
          intro e d hd he A
          obtain⟨e12,e3,h123,qG,h3⟩ := factor he
          obtain⟨e1,e2,h12',h1,h2⟩ := factor qG
          obtain⟨k1,_,hk1,rfl⟩ := w e1 h1
          obtain⟨k2,_,hk2,rfl⟩ := i e2 h2
          obtain⟨k3,_,hk3,rfl⟩ := C e3 h3
          rw [<- h123, <- h12'] at A ⊢
          exact ln7 ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd A)
      have ww:(K^256*d0^2).coeff (256*q+(rs5 ri+s))=0 :=
        uxx O R (by fin_cases ri<;>dsimp only[rs5]<;>omega)
      have wx:(J^256*(c0*d0)).coeff (256*q+(rs5 ri+s))=0 :=
        uxx wq R (by fin_cases ri<;>dsimp only[rs5]<;>omega)
      have wy:(d0^256*c0^2).coeff (256*q+(rs5 ri+s))=0 :=
        uxx t R (by fin_cases ri<;>dsimp only[rs5]<;>omega)
      simp only[coeff_add] at hz
      rw [s0,s1,s2,s3,s4,ww,wx,wy,
        m ri hs (by decide) (by decide) (by decide) t w T,
        m ri hs (by decide) (by decide) (by decide) N w z,
        m ri hs (by decide) (by decide) (by decide) M w C,
        g ri hs (by decide) (by decide) O w,
        m ri hs (by decide) (by decide) (by decide) x T z,
        m ri hs (by decide) (by decide) (by decide) L T C,
        g ri hs (by decide) (by decide) t T,
        g ri hs (by decide) (by decide) N z,
        g ri hs (by decide) (by decide) M C,
        m ri hs (by decide) (by decide) (by decide) t w U,
        m ri hs (by decide) (by decide) (by decide) wb w z,
        m ri hs (by decide) (by decide) (by decide) wd w C,
        m ri hs (by decide) (by decide) (by decide) wc w i,
        g ri hs (by decide) (by decide) wq w,
        m ri hs (by decide) (by decide) (by decide) x U z,
        m ri hs (by decide) (by decide) (by decide) L U C,
        g ri hs (by decide) (by decide) t U,
        g ri hs (by decide) (by decide) wb z,
        m ri hs (by decide) (by decide) (by decide) H i C,
        g ri hs (by decide) (by decide) wd C,
        g ri hs (by decide) (by decide) wc i,
        m ri hs (by decide) (by decide) (by decide) x w z,
        m ri hs (by decide) (by decide) (by decide) L w C,
        g ri hs (by decide) (by decide) t w,
        g ri hs (by decide) (by decide) x z,
        g ri hs (by decide) (by decide) L C] at hz
      simp only[add_zero] at hz
      have Q (a b c:ℕ)(ha:a < b)(hb:b < c)(hr:rs5 ri=2^a+2^b+2^c) :
          (l*y^2*h^4).coeff (rs5 ri)=η (m3 Ih 0 avi 1 ard 2 a b c) /\
          (l*y^2*h^2).coeff (rs5 ri)=η (m3 Ih 0 avi 1 ard 1 a b c) /\
          (l*y*h^4).coeff (rs5 ri)=η (m3 Ih 0 avi 0 ard 2 a b c) /\
          (l*y*h^2).coeff (rs5 ri)=η (m3 Ih 0 avi 0 ard 1 a b c) /\
          (l*h*h^2).coeff (rs5 ri)=η (m3 Ih 0 ard 0 ard 1 a b c):=by
        rw [hr]
        refine⟨?_, ?_, ?_, ?_, ?_⟩
        ·rw [<- hl, <- hy, <- hh];simpa only [pow_zero,pow_one,Nat.reducePow] using cLW η Ih 0 7 (by decide) avi 1 7 (by decide) ard 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        ·rw [<- hl, <- hy, <- hh];simpa only [pow_zero,pow_one,Nat.reducePow] using cLW η Ih 0 7 (by decide) avi 1 7 (by decide) ard 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        ·rw [<- hl, <- hy, <- hh];simpa only [pow_zero,pow_one,Nat.reducePow] using cLW η Ih 0 7 (by decide) avi 0 7 (by decide) ard 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        ·rw [<- hl, <- hy, <- hh];simpa only [pow_zero,pow_one,Nat.reducePow] using cLW η Ih 0 7 (by decide) avi 0 7 (by decide) ard 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        ·rw [<- hl, <- hh];simpa only [pow_zero,pow_one,Nat.reducePow] using cLW η Ih 0 7 (by decide) ard 0 5 (by decide) ard 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
      fin_cases ri
      · obtain⟨e0,e1,e2,e3,e4⟩ := Q 5 6 7 (by decide) (by decide) (by decide)
        rw [e0,e1,e2,e3,e4] at hz;exact hz
      · obtain⟨e0,e1,e2,e3,e4⟩ := Q 4 6 7 (by decide) (by decide) (by decide)
        rw [e0,e1,e2,e3,e4] at hz;exact hz
      · obtain⟨e0,e1,e2,e3,e4⟩ := Q 4 5 7 (by decide) (by decide) (by decide)
        rw [e0,e1,e2,e3,e4] at hz;exact hz
      · obtain⟨e0,e1,e2,e3,e4⟩ := Q 3 6 7 (by decide) (by decide) (by decide)
        rw [e0,e1,e2,e3,e4] at hz;exact hz
      · obtain⟨e0,e1,e2,e3,e4⟩ := Q 3 5 7 (by decide) (by decide) (by decide)
        rw [e0,e1,e2,e3,e4] at hz;exact hz
    exact jcm η _ _ _ _ _ wC
  have G (s:ℕ)(hs:s<=5)(ha2:o.natDegree<=s/2)(ha1:p.natDegree<=s/2)
      (h5:(o*J+p*K).natDegree<=s)(wt:2*(s/2)=s) :
      o.coeff (s/2)=0/\p.coeff (s/2)=0:=by
    constructor
    · have h:=(wo s hs ha2 ha1 h5 (s/2)).1
      have wa:=esM o (s/2) ha2
      rw [wt] at wa
      rw [wa, <- pow_add] at h
      exact eq_zero_of_pow_eq_zero h
    · have h:=(wo s hs ha2 ha1 h5 (s/2)).2.1
      have wa:=esM p (s/2) ha1
      rw [wt] at wa
      rw [wa, <- pow_add] at h
      exact eq_zero_of_pow_eq_zero h
  by_cases wm:p=0
  ·
    subst wm
    have wz:o≠0:=wF.resolve_right (not_not.mpr rfl)
    have S (d:ℕ)(hd:d<=2)(hdeg:o.natDegree<=d):o.coeff d=0:=by
      have hz:=congrArg (fun f:F[X]=>f.coeff (256*d+(rs5 0+2*d))) expEq
      rw [coeff_zero] at hz
      have R:rs5 0+2*d < 256:=by simp [rs5];omega
      have wB:(o^2).natDegree<=2*d:=by rw [natDegree_pow];omega
      have s0:=uwf (u:=o) (v:=o^2) (P:=l*y^2*h^4)
        (q:=d) (r:=rs5 0) (s:=2*d) (D:=2*d) wB le_rfl R (by
          intro e j hj he A
          obtain⟨e12,e3,h123,qG,h3⟩ := factor he
          obtain⟨e1,e2,h12',h1,h2⟩ := factor qG
          obtain⟨k1,_,hk1,rfl⟩ := w e1 h1
          obtain⟨k2,_,hk2,rfl⟩ := T e2 h2
          obtain⟨k3,_,hk3,rfl⟩ := z e3 h3
          rw [<- h123, <- h12'] at A ⊢
          exact fnL 0 ⟨2*d,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨j,by omega⟩ (by dsimp;omega) A)
      have ww:(K^256*d0^2).coeff (256*d+(rs5 0+2*d))=0 :=
        uxx O R (by simp [rs5];omega)
      have wx:(J^256*(c0*d0)).coeff (256*d+(rs5 0+2*d))=0 :=
        uxx wq R (by simp [rs5];omega)
      have wy:(d0^256*c0^2).coeff (256*d+(rs5 0+2*d))=0 :=
        uxx t R (by simp [rs5];omega)
      have wg:(o*J).natDegree<=5:=by simpa only [zero_mul,add_zero] using H
      have ws:(o*d0+c0*K).natDegree<=6:=by simpa only [zero_mul,add_zero] using wd
      have wr:(c0*J).natDegree<=6:=by simpa only [zero_mul,zero_add] using wc
      simp only[zero_pow (by decide:(256:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),
        zero_mul,mul_zero,zero_add,add_zero,coeff_add] at hz
      rw [s0,ww,wx,wy,
        m (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) t w T,
        m (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) N w z,
        m (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) M w C,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) O w,
        m (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) x T z,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) t T,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) N z,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) M C,
        m (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) x U z,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) t U,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) wb z,
        m (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) wg i C,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) ws C,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) wr i,
        m (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) (by decide) x w z,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) t w,
        g (q:=d) (s:=2*d) 0 (by omega) (by decide) (by decide) x z] at hz
      simp only[add_zero] at hz
      have wA:(l*y^2*h^4).coeff (rs5 0)≠0:=by
        rw [show rs5 0=2^5+2^6+2^7 by decide]
        have:=cLW η Ih 0 7 (by decide) avi 1 7 (by decide) ard 2 5 (by decide) (by decide) (by decide) (by decide) (by decide:5 < 6) (by decide:6 < 7)
        rw [show l*y^2*h^4=(linear η Ih)^(2^0)*(linear η avi)^(2^1)*(linear η ard)^(2^2) by rw [<- hl, <- hy, <- hh];simp only[pow_zero,pow_one,Nat.reducePow],this]
        exact(map_ne_zero η).mpr (by decide+kernel)
      have wa:o.coeff d^256*(o^2).coeff (2*d)=0:=(mul_eq_zero.mp hz).resolve_right wA
      rw [esM o d hdeg, <- pow_add] at wa
      exact eq_zero_of_pow_eq_zero wa
    have h2:o.coeff 2=0:=S 2 (by decide) we
    have d1:o.natDegree<=1:=byL o 1 we h2
    have h1:o.coeff 1=0:=S 1 (by decide) d1
    have wD:o.natDegree<=0:=byL o 0 d1 h1
    have h0:o.coeff 0=0:=S 0 (by decide) wD
    apply wz
    ext n
    rcases n with _ | _ | _ | n
    ·exact h0
    ·exact h1
    ·exact h2
    ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  clear expEq g m i C z U T w hh hy hl x L t N M O wb wd wc wq
  have B (s:ℕ)(hs:s<=5)(ha2:o.natDegree<=s/2)(ha1:p.natDegree<=s/2)
      (h5:(o*J+p*K).natDegree<=s):(o*J+p*K).coeff s=0:=by
    have h:=(wo s hs ha2 ha1 h5 p.natDegree).2.2
    have wE:p.coeff p.natDegree^256≠0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr wm)
    exact(mul_eq_zero.mp h).resolve_left wE
  have k5:=B 5 (by decide) we wp H
  have wi:(o*J+p*K).natDegree<=4:=byL _ 4 H k5
  obtain⟨a2_2,a1_2⟩ := G 4 (by decide) we wp wi rfl
  have k4:=B 4 (by decide) we wp wi
  have W:o.natDegree<=1:=byL o 1 we a2_2
  have V:p.natDegree<=1:=byL p 1 wp a1_2
  have wv:(o*J+p*K).natDegree<=3:=byL _ 3 wi k4
  have k3:=B 3 (by decide) W V wv
  have wh:(o*J+p*K).natDegree<=2:=byL _ 2 wv k3
  obtain⟨a2_1,a1_1⟩ := G 2 (by decide) W V wh rfl
  have k2:=B 2 (by decide) W V wh
  have wk:o.natDegree<=0:=byL o 0 W a2_1
  have wj:p.natDegree<=0:=byL p 0 V a1_1
  have wu:(o*J+p*K).natDegree<=1:=byL _ 1 wh k2
  have k1:=B 1 (by decide) wk wj wu
  have wg:(o*J+p*K).natDegree<=0:=byL _ 0 wu k1
  obtain⟨_,a1_0⟩ := G 0 (by decide) wk wj wg rfl
  apply wm
  ext n
  rcases n with _ | _ | _ | n
  ·exact a1_0
  ·exact a1_1
  ·exact a1_2
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
theorem lgS(η:BF64 →+* F)
    {c o m d0:F[X]}
    (I:c.natDegree<=2)(wd:o.natDegree<=2)(wb:m.natDegree<=2)(wG:d0.natDegree<=3)
    (wl:c≠0)
    (J:let h:=linear η ard;let y:=linear η avi;let l:=linear η Ih
      let P:=o*h^2+m*h+d0
      o^256*(P+y*c)^2 +
      m^256*c*(P+y*c) +
      (d0^256+l*c^256)*c^2=0):False:=by
  let h:=linear η ard
  let y:=linear η avi
  let l:=linear η Ih
  let P:=o*h^2+m*h+d0
  have K:aHm 0 5 h:=u7f η ard 5 (by decide)
  have wp:aHm 1 6 (h^2):=ccc K
  have wC:aHm 2 7 (h^4):=ftI K
  have wa:aHm 0 7 y:=u7f η avi 7 (by decide)
  have wE:aHm 1 8 (y^2):=ccc wa
  have wq:aHm 0 7 l:=u7f η Ih 7 (by decide)
  have wt:(2:F[X])=0:=CharTwo.two_eq_zero
  have H :
      o^256*o^2*h^4 +
      o^256*c^2*y^2 +
      m^256*c^2*y +
      c^256*c^2*l +
      o^256*m^2*h^2 +
      m^256*(c*o)*h^2 +
      m^256*(c*m)*h +
      (o^256*d0^2+m^256*(c*d0)+d0^256*c^2)=0:=by
    have wy:(P+y*c)^2=o^2*h^4+m^2*h^2+d0^2+y^2*c^2:=by
      unfold P
      linear_combination (o*m*h^3+o*d0*h^2+m*d0*h+P*y*c)*wt
    change o^256*(P+y*c)^2+m^256*c*(P+y*c) +
      (d0^256+l*c^256)*c^2=0 at J
    rw [wy] at J
    unfold P at J
    linear_combination J
  have x (u v:F[X])(d:ℕ)(hu:u.natDegree<=d)(hv:v.natDegree<=d) :
      (u*v).coeff (2*d)=u.coeff d*v.coeff d:=by
    rw [coeff_mul,Finset.sum_eq_single (d,d)]
    · rintro⟨a,b⟩ mem ne
      have wI:a+b=2*d:=Finset.mem_antidiagonal.mp mem
      by_cases ha:a=d
      · have hb:b≠d:=fun h=>ne (Prod.ext ha h)
        omega
      · by_cases wH:a < d
        ·rw [coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega)),mul_zero]
        ·rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega)),zero_mul]
    ·intro h';exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h'
  have p (u:F[X])(d:ℕ)(hd:u.natDegree<=d):(u^2).coeff (2*d)=u.coeff d^2:=by
    rw [_root_.sq,_root_.sq];exact x u u d hd hd
  have g (u:F[X])(d:ℕ)(hd:u.natDegree<=d+1)(hz:u.coeff (d+1)=0) :
      u.natDegree<=d:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases i:n=d+1
    ·rw [i,hz]
    ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have V:(d0^2).natDegree<=6:=by rw [natDegree_pow];omega
  have wj:(c*d0).natDegree<=5:=natDegree_mul_le.trans (by omega)
  have z:(c^2).natDegree<=4:=by rw [natDegree_pow];omega
  by_cases N:o=0
  · subst N
    have U:(c*m).natDegree<=4:=natDegree_mul_le.trans (by omega)
    have A (q s:ℕ)(hs:s<=4):c.coeff q^256*(c^2).coeff s=0:=by
      have L (ri:Fin 2) :
          (m.coeff q^256*(c^2).coeff s)*y.coeff (if ri=0 then 128 else 64) +
          (c.coeff q^256*(c^2).coeff s)*l.coeff (if ri=0 then 128 else 64)=0:=by
        let r:=if ri=0 then 128 else 64
        have t:r+s < 256:=by fin_cases ri<;>simp [r]<;>omega
        have hz:=congrArg (fun f:F[X]=>f.coeff (256*q+(r+s))) H
        rw [coeff_zero] at hz
        have C {P0:F[X]}(hP:aHm 0 7 P0) :
            ∀ e j:ℕ,j<=4->P0.coeff e≠0->(e+j) % 256=r+s->e=r/\j=s:=by
          intro e j hj i D
          obtain⟨k,_,hk,rfl⟩ := hP e i
          fin_cases ri
          · change (2^k+j) % 256=128+s at D
            change 2^k=128/\j=s
            interval_cases k<;>omega
          · change (2^k+j) % 256=64+s at D
            change 2^k=64/\j=s
            interval_cases k<;>omega
        have sy:=uwf (u:=m) (v:=c^2) (P:=y) (q:=q) z hs t (C wa)
        have sl:=uwf (u:=c) (v:=c^2) (P:=l) (q:=q) z hs t (C wq)
        have wD:(m^256*(c*m)*h).coeff (256*q+(r+s))=0:=by
          apply dg6 U t
          intro e j hj i
          obtain⟨k,_,hk,rfl⟩ := K e i
          have:2^k<=32:=Nat.pow_le_pow_right (by decide) hk
          have wn:2^k+j < 256:=by omega
          fin_cases ri
          ·change (2^k+j) % 256≠128+s;rw [Nat.mod_eq_of_lt wn];omega
          ·change (2^k+j) % 256≠64+s;rw [Nat.mod_eq_of_lt wn];omega
        have Q:(m^256*(c*d0)).coeff (256*q+(r+s))=0 :=
          uxx wj t (by fin_cases ri<;>simp [r]<;>omega)
        have R:(d0^256*c^2).coeff (256*q+(r+s))=0 :=
          uxx z t (by fin_cases ri<;>simp [r]<;>omega)
        simp only[zero_pow (by decide:(256:ℕ)≠0),zero_pow (by decide:(2:ℕ)≠0),
          zero_mul,mul_zero,zero_add,add_zero,coeff_add,sy,sl,wD,Q,R] at hz
        exact hz
      have e7:=L 0
      have e6:=L 1
      simp only[↓reduceIte,Fin.isValue,Fin.reduceEq] at e7 e6
      have wA:y.coeff 128=η (cAt avi 0 7):=by simpa [y] using uyz η avi 0 7
      have wz:y.coeff 64=η (cAt avi 0 6):=by simpa [y] using uyz η avi 0 6
      have ww:l.coeff 128=η (cAt Ih 0 7):=by simpa [l] using uyz η Ih 0 7
      have wv:l.coeff 64=η (cAt Ih 0 6):=by simpa [l] using uyz η Ih 0 6
      rw [wA,ww] at e7
      rw [wz,wv] at e6
      have W:(c.coeff q^256*(c^2).coeff s) *
          η (cAt avi 0 7*cAt Ih 0 6+cAt avi 0 6*cAt Ih 0 7)=0:=by
        have wu:(2:F)=0:=CharTwo.two_eq_zero
        simp only[map_add,map_mul]
        linear_combination η (cAt avi 0 7)*e6-η (cAt avi 0 6)*e7 +
          (c.coeff q^256*(c^2).coeff s*η (cAt avi 0 6)*η (cAt Ih 0 7))*wu
      exact(mul_eq_zero.mp W).resolve_right ((map_ne_zero η).mpr llI)
    have c2:c.coeff 2=0:=by
      have h:=A 2 4 (by decide)
      rw [p c 2 I] at h
      exact eq_zero_of_pow_eq_zero (show c.coeff 2^258=0 by linear_combination h)
    have wg:c.natDegree<=1:=g c 1 I c2
    have c1:c.coeff 1=0:=by
      have h:=A 1 2 (by decide)
      rw [p c 1 wg] at h
      exact eq_zero_of_pow_eq_zero (show c.coeff 1^258=0 by linear_combination h)
    have wf:c.natDegree<=0:=g c 0 wg c1
    have ws:c.coeff 0=0:=by
      have h:=A 0 0 (by decide)
      rw [p c 0 wf] at h
      exact eq_zero_of_pow_eq_zero (show c.coeff 0^258=0 by linear_combination h)
    apply wl
    ext n
    rcases n with _ | _ | _ | n
    ·exact ws
    ·exact c1
    ·exact c2
    ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have B (d:ℕ)(hd:d<=2)(hb2:o.natDegree<=d)(hb1:m.natDegree<=d)
      (hc:c.natDegree<=d) :
      o.coeff d=0/\m.coeff d=0/\c.coeff d=0:=by
    have O (q:ℕ) :
        o.coeff q^256*o.coeff d^2=0 /\
        o.coeff q^256*c.coeff d^2=0 /\
        m.coeff q^256*c.coeff d^2=0 /\
        c.coeff q^256*c.coeff d^2=0 /\
        (o.coeff q^256*m.coeff d^2+m.coeff q^256*(c.coeff d*o.coeff d))=0 /\
        m.coeff q^256*(c.coeff d*m.coeff d)=0:=by
      have wo (ri:Fin 5) :
          (o.coeff q^256*o.coeff d^2)*η (Gg (a2P.getD ri.val []) 0) +
          (o.coeff q^256*c.coeff d^2)*η (Gg (a2P.getD ri.val []) 1) +
          (m.coeff q^256*c.coeff d^2)*η (Gg (a2P.getD ri.val []) 2) +
          (c.coeff q^256*c.coeff d^2)*η (Gg (a2P.getD ri.val []) 3) +
          (o.coeff q^256*m.coeff d^2+m.coeff q^256*(c.coeff d*o.coeff d)) *
            η (Gg (a2P.getD ri.val []) 4) +
          (m.coeff q^256*(c.coeff d*m.coeff d)) *
            η (Gg (a2P.getD ri.val []) 5)=0:=by
        have t:rs6 ri+2*d < 256:=by fin_cases ri<;>dsimp only[rs6]<;>omega
        have hz:=congrArg (fun f:F[X]=>f.coeff (256*q+(rs6 ri+2*d))) H
        rw [coeff_zero] at hz
        have S {lo hi:ℕ}{P0:F[X]}(hhi:hi<=8)(hP:aHm lo hi P0) :
            ∀ e j:ℕ,j<=2*d->P0.coeff e≠0->(e+j) % 256=rs6 ri+2*d ->
              e=rs6 ri/\j=2*d:=by
          intro e j hj i D
          obtain⟨k,_,hk,rfl⟩ := hP e i
          exact ln6 ri ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨j,by omega⟩ hj D
        have we:(o^2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have wc:(m^2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have G:(c^2).natDegree<=2*d:=by rw [natDegree_pow];omega
        have wi:(c*o).natDegree<=2*d:=natDegree_mul_le.trans (by omega)
        have wh:(c*m).natDegree<=2*d:=natDegree_mul_le.trans (by omega)
        have s0:=uwf (u:=o) (v:=o^2) (P:=h^4) (q:=q) we le_rfl t (S (by decide) wC)
        have s1:=uwf (u:=o) (v:=c^2) (P:=y^2) (q:=q) G le_rfl t (S (by decide) wE)
        have s2:=uwf (u:=m) (v:=c^2) (P:=y) (q:=q) G le_rfl t (S (by decide) wa)
        have s3:=uwf (u:=c) (v:=c^2) (P:=l) (q:=q) G le_rfl t (S (by decide) wq)
        have s4a:=uwf (u:=o) (v:=m^2) (P:=h^2) (q:=q) wc le_rfl t (S (by decide) wp)
        have wB:=uwf (u:=m) (v:=c*o) (P:=h^2) (q:=q) wi le_rfl t (S (by decide) wp)
        have s5:=uwf (u:=m) (v:=c*m) (P:=h) (q:=q) wh le_rfl t (S (by decide) K)
        have wr:(o^256*d0^2).coeff (256*q+(rs6 ri+2*d))=0 :=
          uxx V t (by fin_cases ri<;>dsimp only[rs6]<;>omega)
        have Q:(m^256*(c*d0)).coeff (256*q+(rs6 ri+2*d))=0 :=
          uxx wj t (by fin_cases ri<;>dsimp only[rs6]<;>omega)
        have R:(d0^256*c^2).coeff (256*q+(rs6 ri+2*d))=0 :=
          uxx z t (by fin_cases ri<;>dsimp only[rs6]<;>omega)
        simp only[coeff_add] at hz
        rw [s0,s1,s2,s3,s4a,wB,s5,wr,Q,R,
          p o d hb2,p m d hb1,p c d hc,
          x c o d hc hb2,x c m d hc hb1] at hz
        simp only[add_zero] at hz
        have w (k:ℕ)(hr:rs6 ri=2^k) :
            (h^4).coeff (rs6 ri)=η (cAt ard 2 k) /\
            (y^2).coeff (rs6 ri)=η (cAt avi 1 k) /\
            y.coeff (rs6 ri)=η (cAt avi 0 k) /\
            l.coeff (rs6 ri)=η (cAt Ih 0 k) /\
            (h^2).coeff (rs6 ri)=η (cAt ard 1 k) /\
            h.coeff (rs6 ri)=η (cAt ard 0 k):=by
          rw [hr]
          refine⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          ·dsimp only[h];simpa only [pow_zero,pow_one,Nat.reducePow] using uyz η ard 2 k
          ·dsimp only[y];simpa only [pow_zero,pow_one,Nat.reducePow] using uyz η avi 1 k
          ·dsimp only[y];simpa only [pow_zero,pow_one,Nat.reducePow] using uyz η avi 0 k
          ·dsimp only[l];simpa only [pow_zero,pow_one,Nat.reducePow] using uyz η Ih 0 k
          ·dsimp only[h];simpa only [pow_zero,pow_one,Nat.reducePow] using uyz η ard 1 k
          ·dsimp only[h];simpa only [pow_zero,pow_one,Nat.reducePow] using uyz η ard 0 k
        fin_cases ri
        · obtain⟨e0,e1,e2,e3,e4,e5⟩ := w 7 (by decide)
          dsimp only[a2P,aK1,Gg,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
          rw [e0,e1,e2,e3,e4,e5] at hz;linear_combination hz
        · obtain⟨e0,e1,e2,e3,e4,e5⟩ := w 6 (by decide)
          dsimp only[a2P,aK1,Gg,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
          rw [e0,e1,e2,e3,e4,e5] at hz;linear_combination hz
        · obtain⟨e0,e1,e2,e3,e4,e5⟩ := w 5 (by decide)
          dsimp only[a2P,aK1,Gg,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
          rw [e0,e1,e2,e3,e4,e5] at hz;linear_combination hz
        · obtain⟨e0,e1,e2,e3,e4,e5⟩ := w 4 (by decide)
          dsimp only[a2P,aK1,Gg,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
          rw [e0,e1,e2,e3,e4,e5] at hz;linear_combination hz
        · obtain⟨e0,e1,e2,e3,e4,e5⟩ := w 3 (by decide)
          dsimp only[a2P,aK1,Gg,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
          rw [e0,e1,e2,e3,e4,e5] at hz;linear_combination hz
      have wF :
          (o.coeff q^256*c.coeff d^2) *
            (o.coeff q^256*m.coeff d^2+m.coeff q^256*(c.coeff d*o.coeff d))^2 *
            (m.coeff q^256*c.coeff d^2)^4 +
          (o.coeff q^256*c.coeff d^2)^3 *
            (m.coeff q^256*(c.coeff d*m.coeff d))^4 +
          (o.coeff q^256*o.coeff d^2) *
            (m.coeff q^256*c.coeff d^2)^6=0:=by
        have h2:(2:F)=0:=CharTwo.two_eq_zero
        linear_combination
          (o.coeff q^256*m.coeff d^2*m.coeff q^256*c.coeff d*o.coeff d *
            o.coeff q^256*c.coeff d^2*(m.coeff q^256*c.coeff d^2)^4 +
           o.coeff q^768*m.coeff q^1024*m.coeff d^4*c.coeff d^10 +
           o.coeff q^256*m.coeff q^1536*o.coeff d^2*c.coeff d^12)*h2
      exact leI η _ _ _ _ _ _ wo wF
    have M:o.coeff d=0:=by
      have h:=(O d).1
      rw [<- pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have wm:c.coeff d=0:=by
      have h:=(O d).2.2.2.1
      rw [<- pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have wk:m.coeff d=0:=by
      have h:=(O o.natDegree).2.2.2.2.1
      rw [M,mul_zero,mul_zero,add_zero] at h
      have wx:o.coeff o.natDegree^256≠0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr N)
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left wx)
    exact⟨M,wk,wm⟩
  obtain⟨b2_2,b1_2,c0_2⟩ := B 2 (by decide) wd wb I
  have db2_1:=g o 1 wd b2_2
  have E:=g m 1 wb b1_2
  have dc0_1:=g c 1 I c0_2
  obtain⟨b2_1,b1_1,c0_1⟩ := B 1 (by decide) db2_1 E dc0_1
  have db2_0:=g o 0 db2_1 b2_1
  have T:=g m 0 E b1_1
  have dc0_0:=g c 0 dc0_1 c0_1
  obtain⟨_,_,c0_0⟩ := B 0 (by decide) db2_0 T dc0_0
  apply wl
  ext n
  rcases n with _ | _ | _ | n
  ·exact c0_0
  ·exact c0_1
  ·exact c0_2
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
