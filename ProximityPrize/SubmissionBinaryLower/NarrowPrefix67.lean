import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
import ProximityPrize.SubmissionBinaryLower.Narrow61Base
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq uoI
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F]
section
variable {S:Source F}{h l p:F[X]}
private def wm(h u v:F[X])(m k:ℕ)(i:Fin (m+1)×Bool×Fin (k+1)):F[X]:=
 h^i.1.val*pick u v i.2.1*Polynomial.X^i.2.2.val
private lemma wo{ι:Type} [Fintype ι](P:ι->F[X])
 (o:∀i,P i≠0)(d:Function.Injective (fun i=>(P i).natDegree))
 (w:ι->F)(m:w≠0):(∑ i,C (w i)*P i)≠0:=by
 classical
 intro b
 obtain⟨k,n⟩:∃k,w k≠0:=by by_contra! h;exact m (funext h)
 have a:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 obtain⟨i,hi,top⟩:=Finset.exists_max_image _ (fun i=>(P i).natDegree) a
 have p:=(Finset.mem_filter.mp hi).2
 have e:=congrArg (fun f:F[X]=>f.coeff (P i).natDegree) b
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 ·rw[coeff_C_mul] at e
  exact(mul_ne_zero p (leadingCoeff_ne_zero.mpr (o i))) e
 ·intro j _ c
  rw[coeff_C_mul]
  by_cases g:w j=0
  ·rw[g,zero_mul]
  have l:=lt_of_le_of_ne (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)) (fun b=>c (d b))
  rw[coeff_eq_zero_of_natDegree_lt l,mul_zero]
 ·simp
lemma Frame.fx7(f:Frame S 256 8192 h l p)(A:h.natDegree=8192)
 (m c k r M:ℕ)(G:max S.e.natDegree p.natDegree<=c)
 (V:k<=1218)(K:S.U.natDegree=256*S.e.natDegree+2048\/S.U.natDegree=256*S.e.natDegree+4096)
 (E:0<r)(O:r<=256)(high:m*8192+S.U.natDegree+k<(M+1)*r)
 (o:(m*c+k+1)*r<(m+1)*(2*(k+1))):Pb S M:=by
 have B:h≠0:=by intro z;rw[z,natDegree_zero] at A;omega
 have I:GQ S 1 0 c (1:F[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans G),?_⟩
  intro R _ _ σ x y nil v L N
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have J:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ G
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil v L N
  rw[f.ej,eval₂_add,eval₂_mul] at v
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination v
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have H:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let R:=wm h S.U (S.e^S.ℓ) m k
 have T (z):GQ S m S.ℓ (m*c+k) (R z):=by
  have a:GQ S m 0 (m*c) (h^z.1.val):=by
   have q:=(I.pow (m-z.1.val)).mul (J.pow z.1.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel (show z.1.val<=m by omega)] at q
   exact q
  have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [R,wm] using ((a.mul b).shift z.2.2.val).raise
   (show m*c+0+z.2.2.val<=m*c+k by omega)
 have top (z):(R z).natDegree<=m*8192+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ (by unfold pick;split;exact le_rfl;exact H)
   rw[natDegree_pow,A]
   exact Nat.mul_le_mul_right 8192 oT
  rw[natDegree_X_pow];omega
 have P:(m*c+k+1)*r<Fintype.card (Fin (m+1)×Bool×Fin (k+1)):=by
  simpa only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using o
 have D (b:Bool):pick S.U (S.e^S.ℓ) b≠0:=by
  unfold pick;split;exact f.un;exact pow_ne_zero _ f.en
 have Q (i):R i≠0:=mul_ne_zero (mul_ne_zero (pow_ne_zero _ B) (D _)) (pow_ne_zero _ X_ne_zero)
 have s (i:Fin (m+1))(b:Bool)(t:Fin (k+1)):
   (R (i,b,t)).natDegree=i.val*8192+(if b then S.U.natDegree else 256*S.e.natDegree)+t.val:=by
  unfold R wm
  simp only
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ B) (D _)) (pow_ne_zero _ X_ne_zero),
    natDegree_mul (pow_ne_zero _ B) (D _),natDegree_pow,A,natDegree_X_pow]
  unfold pick;split;rfl;rw[natDegree_pow,f.len]
 have n:Function.Injective (fun z=>(R z).natDegree):=by
  rintro⟨i,b,t⟩ ⟨j,d,u⟩ eq
  dsimp only at eq
  rw[s,s] at eq
  cases b<;>cases d<;>simp only[Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at eq ⊢<;>first | omega | exact⟨Fin.ext oT,True.intro,Fin.ext oT⟩
 obtain⟨g,gn,dg,w⟩:=atq S R m S.ℓ (m*c+k) r _ T top
   (wo R Q n) (by rwa [f.len]) P
 exact⟨r,E,g,gn,dg.trans_lt high,w⟩
end
namespace fll
section StratumAndPrice61
variable [CharP F 2]
lemma fq6(i:ℕ)(p q:F[X]):
    residue 256 i (p*q^256)=residue 256 i p*q^256:=by
  ext n
  rw[coeff_residue,coeff_mul,coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro⟨u,v⟩ mem
    have a:u+v=n:=Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z:(q^256).coeff v=0
    ·rw[z,mul_zero,mul_zero]
    obtain⟨k,hk,_⟩ := uiL q 8 v (by simpa using z)
    norm_num at hk
    rw[coeff_residue,ite_eq_left (show u % 256=i by omega)]
  · symm
    apply Finset.sum_eq_zero
    rintro⟨u,v⟩ mem
    have a:u+v=n:=Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z:(q^256).coeff v=0
    ·rw[z,mul_zero]
    obtain⟨k,hk,_⟩ := uiL q 8 v (by simpa using z)
    norm_num at hk
    rw[coeff_residue,ite_eq_right (show u % 256≠i by omega),zero_mul]
private lemma wq[PerfectRing F 2](i:ℕ)(p:F[X]):
    ∃ q:F[X],residue 256 i p=Polynomial.X^i*q^256:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain⟨a,ea⟩ := hp
    obtain⟨b,eb⟩ := hq
    exact⟨a+b,by rw[residue_add,ea,eb,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    by_cases e:n % 256=i
    · have h:residue 256 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        ·subst j;simp[coeff_residue,e]
        ·simp[coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[8]) c
      have d:z^256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine⟨C z*Polynomial.X^(n/256), ?_⟩
      rw[h, <- C_mul_X_pow_eq_monomial,mul_pow, <- map_pow,d, <- pow_mul,mul_left_comm, <- pow_add,
        show i+n/256*256=n by omega]
    · refine⟨0, ?_⟩
      rw[zero_pow (by decide:(256:ℕ)≠0),mul_zero]
      ext j
      by_cases k:n=j
      ·subst j;simp[coeff_residue,e]
      ·simp[coeff_residue,coeff_monomial,k]
lemma uxG[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 256 i p=Polynomial.X^i*q^256/\256*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩ := wq i p
 refine⟨q,e, ?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 256 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma wl{g b f W p h d a c w:F[X]}{i:ℕ}
  (C:b.natDegree<=800)(D:f.natDegree<=1060)(L:W.natDegree<=7075)
  (o:h.natDegree=32)
  (e:g*(h^2)^256+b*h^256+f=W*p^256)
  (u:residue 256 i g=Polynomial.X^i*d^256)
  (t:residue 256 i b=Polynomial.X^i*a^256)
  (v:residue 256 i f=Polynomial.X^i*c^256)
  (H:residue 256 i W=Polynomial.X^i*w^256)
  (E:256*a.natDegree<=b.natDegree)
  (G:256*c.natDegree<=f.natDegree)
  (M:256*w.natDegree<=W.natDegree):
  d*h^2+a*h+c=w*p /\
  w^256*g=W*d^256 /\
  w^256*b=W*a^256 /\
  w^256*f=W*c^256:=by
 have y:=congrArg (residue 256 i) e
 rw[residue_add,residue_add,fq6,fq6,fq6,
  u,t,v,H,mul_assoc,mul_assoc,mul_assoc, <- mul_add, <- mul_add] at y
 have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) y
 have r:d*h^2+a*h+c=w*p:=by
  have I:(d*h^2+a*h+c)^(2^8)=(w*p)^(2^8):=by
   rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow]
   exact s
  have z:(d*h^2+a*h+c-w*p)^(2^8)=0:=by
   rw[sub_pow_char_pow _ _ 8,I,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 have n:(w^256*g-W*d^256)*(h^2)^256 +
   (w^256*b-W*a^256)*h^256 +
   (w^256*f-W*c^256)=0:=by
  linear_combination w^256*e-W*s
 have x:h≠0:=by intro J;rw[J,natDegree_zero] at o;omega
 have m:((w^256*b-W*a^256)*h^256).natDegree<=16067:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow,o]
  have K:(w^256*b-W*a^256).natDegree<=7875:=by
   apply(natDegree_sub_le _ _).trans
   apply max_le
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  omega
 have q:(w^256*f-W*c^256).natDegree<=8135:=by
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have B:w^256*g=W*d^256:=by
  by_contra k
  have l:16384<=((w^256*g-W*d^256)*(h^2)^256).natDegree:=by
   rw[natDegree_mul (sub_ne_zero.mpr k) (pow_ne_zero _ (pow_ne_zero _ x)),
    natDegree_pow,natDegree_pow,o]
   omega
  have j:(w^256*g-W*d^256)*(h^2)^256=
    -((w^256*b-W*a^256)*h^256+(w^256*f-W*c^256)):=by
   linear_combination n
  rw[j,natDegree_neg] at l
  have N:=(natDegree_add_le _ _).trans (max_le m (q.trans oQ))
  omega
 rw[B,sub_self,zero_mul,zero_add] at n
 have A:w^256*b=W*a^256:=by
  by_contra k
  have l:8192<=((w^256*b-W*a^256)*h^256).natDegree:=by
   rw[natDegree_mul (sub_ne_zero.mpr k) (pow_ne_zero _ x),natDegree_pow,o]
   omega
  have j:(w^256*b-W*a^256)*h^256=-(w^256*f-W*c^256):=by
   linear_combination n
  rw[j,natDegree_neg] at l
  omega
 rw[A,sub_self,zero_mul,zero_add] at n
 exact⟨r,B,A,sub_eq_zero.mp n⟩
lemma mgQ[PerfectRing F 2](η:BF64 →+* F)
    {f g a k j v W p e U:F[X]}
    (we:f.natDegree<=670)(wd:g.natDegree<=670)(wc:a.natDegree<=670)
    (wh:k.natDegree<=670)(wg:j.natDegree<=670)(wf:v.natDegree<=670)
    (lo:9984<=U.natDegree)(O:W≠0)(en:e≠0)
    (x:f*(linear η FY)^2+g*linear η FY+a=W*e^256)
    (N:k*(linear η FY)^2+j*linear η FY+v=W*U)
    (eu:U=linear η Ih*e^256+p^256)
    (K:k*p^2+j*e*p+v*e^2=0):False:=by
  have un:U≠0:=by intro zu;rw[zu,natDegree_zero] at lo;omega
  have wk:(linear η FY).natDegree<=8192:=ujC η FY 13 oQ
  have dW:W.natDegree<=7070:=by
    have dl:(k*(linear η FY)^2+j*linear η FY+v).natDegree<=17054:=by
      apply(natDegree_add_le _ _).trans
      refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) oT
      ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
      ·exact natDegree_mul_le.trans oT
    rw[N,natDegree_mul O un] at dl
    omega
  let y:=linear η avi
  let h:=linear η ard
  let l:=linear η Ih
  have dy:y.natDegree<=128:=ujC η avi 7 oQ
  have M:h.natDegree=32:=Kt η ard 5 oQ (by decide+kernel)
  have dl:l.natDegree<=128:=ujC η Ih 7 oQ
  have B:(2:F[X])=0:=CharTwo.two_eq_zero
  have u:(linear η FY)^2=y^2+(h^2)^256:=by
    rw[fv6 η,add_pow_char];ring
  let L:=a+g*y+f*y^2
  let c:=k+l*f
  let b:=j+l*g
  let r:=v+l*a+b*y+c*y^2
  have wi:L.natDegree<=926:=by
    apply(natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le oT ?_)) ?_
    ·exact natDegree_mul_le.trans oT
    ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have wa:c.natDegree<=798:=
    (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
  have V:b.natDegree<=798:=
    (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
  have wj:r.natDegree<=1054:=by
    apply(natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    ·exact(natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
    ·exact natDegree_mul_le.trans oT
    ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have G:f*(h^2)^256+g*h^256+L=W*e^256:=by
    rw[u,fv6 η] at x
    unfold L;change f*(y^2+(h^2)^256)+g*(y+h^256)+a=W*e^256 at x
    linear_combination x
  have A:c*(h^2)^256+b*h^256+r=W*p^256:=by
    rw[u,fv6 η,eu] at N
    change k*(y^2+(h^2)^256)+j*(y+h^256)+v=W*(l*e^256+p^256) at N
    unfold c b r
    linear_combination N+l*G+(l*W*e^256)*B
  by_cases hA:f=0/\g=0
  ·
    obtain⟨hA2,hA1⟩ := hA
    rw[hA2,hA1,zero_mul,zero_mul,zero_add,zero_add] at x
    have I:a≠0:=by
      intro z;rw[z] at x
      exact mul_ne_zero O (pow_ne_zero 256 en) x.symm
    let i:=a.natDegree % 256
    obtain⟨c0,ec0,dc0⟩ := uxG i a
    obtain⟨b2,eb2,db2⟩ := uxG i k
    obtain⟨b1,eb1,db1⟩ := uxG i j
    obtain⟨d0,ed0,dd0⟩ := uxG i r
    obtain⟨w,ew,dw⟩ := uxG i W
    have J:c0≠0:=by
      intro z
      have E:a.coeff a.natDegree≠0:=leadingCoeff_ne_zero.mpr I
      have m:(residue 256 i a).coeff a.natDegree=a.coeff a.natDegree:=by
        rw[coeff_residue,ite_eq_left rfl]
      rw[ec0,z,zero_pow (by decide:(256:ℕ)≠0),mul_zero,coeff_zero] at m
      exact E m.symm
    have H:(0:F[X])*(h^2)^256+0*h^256+a=W*e^256:=by simpa using x
    have q:residue 256 i 0=Polynomial.X^i*(0:F[X])^256:=by
      ext n;simp[coeff_residue]
    obtain⟨x1,_,_,x4⟩ := wl (by simp) oT oT M H
      q q ec0 ew (by simp) dc0 dw
    have t:c=k:=by simp[c,hA2]
    have s:b=j:=by simp[b,hA1]
    rw[t,s] at A
    obtain⟨y1,y2,y3,y4⟩ := wl oT oT oT M A
      eb2 eb1 ed0 ew db1 dd0 dw
    have D:c0=w*e:=by simpa using x1
    have d:r=v+l*a+j*y+k*y^2:=by simp[r,s,t]
    have wb:r.natDegree<=926:=by
      rw[d]
      apply(natDegree_add_le _ _).trans
      refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
      ·exact(natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
      ·exact natDegree_mul_le.trans oT
      ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
    have o:
        b2^256*(b2*h^2+b1*h+d0+y*c0)^2 +
        b1^256*c0*(b2*h^2+b1*h+d0+y*c0) +
        (d0^256+l*c0^256)*c0^2=0:=by
      have C:(b2*h^2+b1*h+d0+y*c0)^2=w^2*(p^2+y^2*e^2):=by
        rw[y1,D,add_pow_char];ring
      have R:c0*(b2*h^2+b1*h+d0+y*c0)=w^2*(e*p+y*e^2):=by
        rw[y1,D];ring
      have Q:c0^2=w^2*e^2:=by rw[D];ring
      rw[C,mul_assoc (b1^256),R,Q]
      apply mul_left_cancel₀ O
      linear_combination w^2*w^256*K
        - w^2*(p^2+y^2*e^2)*y2
        - w^2*(e*p+y*e^2)*y3
        - w^2*e^2*y4
        - w^2*l*e^2*x4
        + w^2*e^2*w^256*d
        + (w^2*w^256*(k*y^2*e^2+j*y*e^2+l*a*e^2))*B
    exact lgS η oT oT oT oT J o
  ·
    let T:=if f=0 then g else f
    have P:T≠0:=by unfold T;split<;>tauto
    let i:=T.natDegree % 256
    obtain⟨a2,ea2,da2⟩ := uxG i f
    obtain⟨a1,ea1,da1⟩ := uxG i g
    obtain⟨c0,ec0,dc0⟩ := uxG i L
    obtain⟨b2,eb2,db2⟩ := uxG i c
    obtain⟨b1,eb1,db1⟩ := uxG i b
    obtain⟨d0,ed0,dd0⟩ := uxG i r
    obtain⟨w,ew,dw⟩ := uxG i W
    have S:a2≠0\/a1≠0:=by
      by_contra! z
      have E:T.coeff T.natDegree≠0:=leadingCoeff_ne_zero.mpr P
      have m:(residue 256 i T).coeff T.natDegree=T.coeff T.natDegree:=by
        rw[coeff_residue,ite_eq_left rfl]
      have tr:residue 256 i T=0:=by
        unfold T;split
        ·rw[ea1,z.2,zero_pow (by decide:(256:ℕ)≠0),mul_zero]
        ·rw[ea2,z.1,zero_pow (by decide:(256:ℕ)≠0),mul_zero]
      rw[tr,coeff_zero] at m
      exact E m.symm
    obtain⟨x1,x2,x3,x4⟩ := wl oT oT oT M G
      ea2 ea1 ec0 ew da1 dc0 dw
    obtain⟨y1,y2,y3,y4⟩ := wl oT oT oT M A
      eb2 eb1 ed0 ew db1 dd0 dw
    have o:
        (b2^256+l*a2^256)*((b2*h^2+b1*h+d0)+y*(a2*h^2+a1*h+c0))^2 +
        (b1^256+l*a1^256)*(a2*h^2+a1*h+c0) *
          ((b2*h^2+b1*h+d0)+y*(a2*h^2+a1*h+c0)) +
        (d0^256+l*c0^256)*(a2*h^2+a1*h+c0)^2=0:=by
      rw[x1,y1]
      apply mul_left_cancel₀ O
      have C:(w*p+y*(w*e))^2=w^2*p^2+y^2*w^2*e^2:=by
        rw[add_pow_char];ring
      rw[C]
      linear_combination w^2*w^256*K
        - w^2*(p^2+y^2*e^2)*(y2+l*x2)
        - w^2*(e*p+y*e^2)*(y3+l*x3)
        - w^2*e^2*(y4+l*x4)
        + (w^2*w^256*(k*y^2*e^2+j*y*e^2 +
            l*f*p^2+2*l*f*y^2*e^2 +
            l*g*e*p+2*l*g*y*e^2+l*a*e^2))*B
    exact lSQ η oT oT oT oT oT oT
      S o
variable {S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η FY
local notation "Lo" => linear η Ih
attribute [local irreducible] linear
private lemma wn(f:Frame S 256 8192 Hi Lo p)
    (s:S.e.natDegree<=67)(t:p.natDegree<=67)(v:9984<=S.U.natDegree)
    (r: ¬ Pb S ((16384+S.U.natDegree+10*(S.U.natDegree/256))/5))
    {a b c W:F[X]}(j:a.natDegree<=670)(h:b.natDegree<=670)(g:c.natDegree<=670)
    (k:a*Hi^2+b*Hi+c=W*S.U):
    a*p^2+b*S.e*p+c*S.e^2=0:=by
  by_contra n
  apply r
  refine⟨1,by decide,a*p^2+b*S.e*p+c*S.e^2,n, ?_, ?_⟩
  · apply(natDegree_add_le _ _).trans_lt
    refine max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_
    ·exact natDegree_mul_le.trans_lt (by rw[natDegree_pow];omega)
    ·exact natDegree_mul_le.trans_lt (Nat.add_le_add natDegree_mul_le le_rfl |>.trans_lt oT)
    ·exact natDegree_mul_le.trans_lt (by rw[natDegree_pow];omega)
  · intro R _ _ σ x y nil l m u
    rw[pow_one] at nil
    have d:(2:F[X])=0:=CharTwo.two_eq_zero
    have z:a*p^2+b*S.e*p+c*S.e^2=
        S.J*(a*S.J+b*S.e)+W*S.e^2*S.U:=by
      rw[f.ej]
      linear_combination S.e^2*k-(a*Hi*S.e*p+a*Hi^2*S.e^2+b*Hi*S.e^2)*d
    rw[nil,add_zero,z,map_add,map_mul,map_mul]
    have q:(eval₂RingHom σ x) S.J=0:=l
    have o:(eval₂RingHom σ x) S.U=0:=m
    rw[q,o,zero_mul,mul_zero,add_zero]
private lemma wp[PerfectRing F 2](f:Frame S 256 8192 Hi Lo p)
    (B:9984<=S.U.natDegree)(E:S.e.natDegree<=67)(G:p.natDegree<=67)
    (I: ¬ Pb S ((16384+S.U.natDegree+10*(S.U.natDegree/256))/5))
    {m l k j h g:F[X]}
    (q:m.natDegree<=670)(o:l.natDegree<=670)(n:k.natDegree<=670)
    (c:j.natDegree<=670)(b:h.natDegree<=670)(a:g.natDegree<=670)
    (A:(m*Hi^2+l*Hi+k)*S.U=(j*Hi^2+h*Hi+g)*S.e^S.ℓ):
    m=0/\l=0/\k=0/\j=0/\h=0/\g=0:=by
  have H:S.e^S.ℓ∣m*Hi^2+l*Hi+k:=
    f.redU.symm.dvd_of_dvd_mul_right ⟨j*Hi^2+h*Hi+g,by rw[A,mul_comm]⟩
  obtain⟨W,hw⟩ := H
  rw[mul_comm (S.e^S.ℓ)] at hw
  have v:j*Hi^2+h*Hi+g=W*S.U:=by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw[<- A,hw];ring
  have u:(Hi).natDegree=8192:=Kt η FY 13 unA.1 unA.2
  have y:Hi≠0:=by intro z;rw[z,natDegree_zero] at u;omega
  by_cases D:W=0
  · have t (a2 a1 a0:F[X])(d2:a2.natDegree<=670)(d1:a1.natDegree<=670)(d0:a0.natDegree<=670)
        (he:a2*Hi^2+a1*Hi+a0=0):a2=0/\a1=0/\a0=0:=by
      have s:a2=0:=by
        by_contra w
        have J:16384<=(a2*Hi^2).natDegree:=by
          rw[natDegree_mul w (pow_ne_zero 2 y),natDegree_pow,u];omega
        have C:(a1*Hi+a0).natDegree<=8862:=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
        have d:(a1*Hi+a0).natDegree < (a2*Hi^2).natDegree:=by omega
        have x:=natDegree_add_eq_left_of_natDegree_lt d
        rw[show a2*Hi^2+(a1*Hi+a0)=0 by linear_combination he,natDegree_zero] at x
        omega
      rw[s,zero_mul,zero_add] at he
      have r:a1=0:=by
        by_contra w
        have d:a0.natDegree < (a1*Hi).natDegree:=by rw[natDegree_mul w y,u];omega
        have x:=natDegree_add_eq_left_of_natDegree_lt d
        rw[he,natDegree_zero,natDegree_mul w y,u] at x
        omega
      rw[r,zero_mul,zero_add] at he
      exact⟨s,r,he⟩
    rw[D,zero_mul] at hw v
    obtain⟨a2,a1,a0⟩ := t m l k q o n hw
    obtain⟨b2,b1,b0⟩ := t j h g c b a v
    exact⟨a2,a1,a0,b2,b1,b0⟩
  rw[f.len] at hw
  exact False.elim (mgQ η q o n c b a B D f.en hw v
    (by rw[f.eu,f.len]) (wn η f E G B I c b a v))
lemma hOU[PerfectRing F 2](f:Frame S 256 8192 Hi Lo p)
    (x:9984<=S.U.natDegree)(G:S.U.natDegree<=17152):
    Pb S ((16384+S.U.natDegree+10*(S.U.natDegree/256))/5):=by
  let c:=S.U.natDegree/256
  have t:=f.top
  have E:c<=67:=by unfold c;omega
  have n:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
  have o:S.e.natDegree<=67:=by omega
  have s:p.natDegree<=67:=by omega
  have l:(Hi).natDegree=8192:=Kt η FY 13 unA.1 unA.2
  have k:=f.u4e l oQ c n
  by_contra m
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 3×Bool×Fin (10*c+1)):F[X]:=
    Hi^z.1.val*pick S.U (S.e^S.ℓ) z.2.1*Polynomial.X^z.2.2.val
  have A (z):GQ S 2 S.ℓ (2*c+10*c) (B z):=by
    have y:GQ S 2 0 (2*c) (Hi^z.1.val):=by
      have q:=(k.1.pow (2-z.1.val)).mul (k.2.pow z.1.val)
      have v:z.1.val<=2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel v] at q
      exact q
    have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((y.mul b).shift z.2.2.val).raise oT
  have top (z):(B z).natDegree<=16384+S.U.natDegree+10*c:=by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      ·rw[natDegree_pow,l];have:=z.1.isLt;omega
      · unfold pick;split
        ·exact le_rfl
        ·rw[natDegree_pow,f.len];omega
    ·rw[natDegree_X_pow];have:=z.2.2.isLt;omega
  have h (w:Fin 3×Bool×Fin (10*c+1)->F)(hn:w≠0):(∑ z,C (w z)*B z)≠0:=by
    let r (i:Fin 3)(j:Bool):F[X]:=row (fun t=>w (i,j,t))
    have u:(∑ z,C (w z)*B z)=
        (r 2 true*Hi^2+r 1 true*Hi+r 0 true)*S.U +
        (r 2 false*Hi^2+r 1 false*Hi+r 0 false)*S.e^S.ℓ:=by
      rw[Fintype.sum_prod_type]
      simp only[Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
      have mk (i:Fin 3)(j:Bool):
          (∑ t:Fin (10*c+1),C (w (i,j,t))*B (i,j,t))=
            r i j*Hi^i.val*pick S.U (S.e^S.ℓ) j:=by
        unfold r row
        rw[Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B;ring
      simp only[mk,pick,ite_true,Bool.false_eq_true,ite_false,
        Fin.val_zero,Fin.val_one,Fin.val_two]
      ring
    intro z
    rw[u] at z
    have d (i:Fin 3)(j:Bool):(r i j).natDegree<=670:=(arF _).trans oT
    have g:(2:F[X])=0:=CharTwo.two_eq_zero
    obtain⟨a2,a1,a0,b2,b1,b0⟩ := wp η f x o s m
      (d 2 true) (d 1 true) (d 0 true) (d 2 false) (d 1 false) (d 0 false)
      (by linear_combination z-((r 2 false*Hi^2+r 1 false*Hi+r 0 false)*S.e^S.ℓ)*g)
    have D: ∀ (i:Fin 3)(j:Bool),r i j=0:=by
      intro i j
      fin_cases i<;>cases j
      ·exact b0
      ·exact a0
      ·exact b1
      ·exact a1
      ·exact b2
      ·exact a2
    apply hn
    funext ⟨i,j,t⟩
    exact row_zero _ (D i j) t
  have a:(2*c+10*c+1)*5 < Fintype.card (Fin 3×Bool×Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain⟨q,hq,dq,jS⟩ := atq S B 2 S.ℓ (2*c+10*c) 5 _ A top h
    (by rw[f.len];decide) a
  exact m ⟨5,by decide,q,hq,by unfold c at *;omega,jS⟩
