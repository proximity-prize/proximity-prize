import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.JPaint65
import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.DE.ei6
open Polynomial Fq uoI ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wd{a:F[X]}(b:0<a.natDegree):a≠0:=by
 intro z;rw[z,natDegree_zero] at b;omega
private lemma wh{a b c h:F[X]}(d:a≠0)
 (db:b.natDegree<=16)(k:c.natDegree<=16)(f:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by
 have g:h≠0:=wd oT
 have e:=natDegree_mul d (pow_ne_zero 2 g)
 rw[natDegree_pow,f] at e
 have j:(b*h).natDegree<=144:=natDegree_mul_le.trans oT
 rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt oT)]
 omega
private lemma wi{a b c A B D h w e p:F[X]}
 (K:IsCoprime e p)(x:w≠0)
 (lo:161<=e.natDegree)(hi:e.natDegree<=198)(S:p.natDegree<=e.natDegree)
 (da:a.natDegree<=16)(db:b.natDegree<=16)(dc:c.natDegree<=16)
 (dA:A.natDegree<=16)(W:B.natDegree<=16)(i:D.natDegree<=16)
 (L:h.natDegree=128)
 (n:a*h^2+b*h+c=w*e)(m:A*h^2+B*h+D=w*p):False:=by
 have O:e≠0:=wd oT
 have y:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
    (show b.natDegree+h.natDegree<=144 by omega)) oT)
  rw[z,zero_mul,zero_add] at n
  rw[n,natDegree_mul x O] at t;omega
 have sz:=wh y db dc L
 rw[n,natDegree_mul x O] at sz
 have P:A.natDegree<=a.natDegree:=by
  by_cases z:A=0
  ·simp[z]
  have v:=wh z W i L
  rw[m] at v
  have t:=natDegree_mul_le (p:=w) (q:=p)
  omega
 let M:=a*B-A*b
 let N:=a*D-A*c
 let Q:=b*D-B*c
 have dm:M.natDegree<=a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) (natDegree_mul_le.trans oT))
 have dn:N.natDegree<=a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) (natDegree_mul_le.trans oT))
 have dq:Q.natDegree<=32:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) (natDegree_mul_le.trans oT))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*m-A*n
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*m-(A*h+B)*n
 have j:M*Q=N^2:=by
  by_contra ne
  have J:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have wc:=natDegree_le_of_dvd J (sub_ne_zero.mpr ne)
  have C:(M*Q-N^2).natDegree<=a.natDegree+48:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans oT) (by rw[natDegree_pow];omega))
  omega
 have R:M≠0:=by
  intro z
  rw[z,zero_mul] at j
  rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero j.symm] at r
  have u:=(mul_eq_zero.mp r.symm).resolve_left x
  have dv:e∣a:=K.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv y
  omega
 let U:=M*(a*h+b)-N*a
 let V:=M*(A*h+B)-N*A
 have H:p*U=e*V:=by
  apply mul_left_cancel₀ x
  unfold U V
  linear_combination j-M*t+N*r
 have un:U≠0:=by
  intro z
  have hn:h≠0:=wd oT
  have d:=natDegree_mul y hn
  have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have G:a*h+b≠0:=wd oT
  have T:=natDegree_mul R G
  have wa:=natDegree_mul_le (p:=N) (q:=a)
  rw[sub_eq_zero.mp z] at T
  omega
 let f:=M*(a*h+b)^2+Q*a^2
 let g:=M*(A*h+B)^2+Q*A^2
 have s:(2:F[X])=0:=CharTwo.two_eq_zero
 have o:U^2=M*f:=by
  unfold U f
  rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N a,<-j];ring
 have I:V^2=M*g:=by
  unfold V g
  rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N A,<-j];ring
 have G:f≠0:=by intro q;apply pow_ne_zero 2 un;rw[o,q,mul_zero]
 have l:p^2*f=e^2*g:=by
  apply mul_left_cancel₀ R
  rw[mul_left_comm,<-o,mul_left_comm M,<-I,<-mul_pow,<-mul_pow,H]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow K
 have E:e^2∣f:=pc.dvd_of_dvd_mul_left ⟨g,l⟩
 have k:=natDegree_le_of_dvd E G
 rw[natDegree_pow] at k
 have wb:(a*h+b).natDegree<=144:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) oT)
 have C:f.natDegree<=320:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega
lemma fq5(i:ℕ)(p q:F[X]):
    residue 128 i (p*q^128)=residue 128 i p*q^128:=by
  ext n
  rw[coeff_residue,coeff_mul,coeff_mul]
  split_ifs with h
  · apply Finset.sum_congr rfl
    rintro⟨u,v⟩ mem
    have a:u+v=n:=Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z:(q^128).coeff v=0
    ·rw[z,mul_zero,mul_zero]
    obtain⟨k,hk,_⟩ := uiL q 7 v (by simpa using z)
    norm_num at hk
    rw[coeff_residue,ite_eq_left (show u % 128=i by omega)]
  · symm
    apply Finset.sum_eq_zero
    rintro⟨u,v⟩ mem
    have a:u+v=n:=Finset.mem_antidiagonal.mp mem
    dsimp only
    by_cases z:(q^128).coeff v=0
    ·rw[z,mul_zero]
    obtain⟨k,hk,_⟩ := uiL q 7 v (by simpa using z)
    norm_num at hk
    rw[coeff_residue,ite_eq_right (show u % 128≠i by omega),zero_mul]
private lemma wo[PerfectRing F 2](i:ℕ)(p:F[X]):
    ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain⟨a,ea⟩ := hp
    obtain⟨b,eb⟩ := hq
    exact⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    by_cases e:n % 128=i
    · have h:residue 128 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        ·subst j;simp[coeff_residue,e]
        ·simp[coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[7]) c
      have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
      refine⟨C z*Polynomial.X^(n/128), ?_⟩
      rw[h, <- C_mul_X_pow_eq_monomial,mul_pow, <- map_pow,d, <- pow_mul,mul_left_comm, <- pow_add,
        show i+n/128*128=n by omega]
    · refine⟨0, ?_⟩
      rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
      ext j
      by_cases k:n=j
      ·subst j;simp[coeff_residue,e]
      ·simp[coeff_residue,coeff_monomial,k]
lemma u8h[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩ := wo i p
 refine⟨q,e, ?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma we{k j l W p h b a c w:F[X]}{i:ℕ}
  (e:k*(h^2)^128+j*h^128+l=W*p^128)
  (f:residue 128 i k=Polynomial.X^i*b^128)
  (d:residue 128 i j=Polynomial.X^i*a^128)
  (g:residue 128 i l=Polynomial.X^i*c^128)
  (n:residue 128 i W=Polynomial.X^i*w^128):
  b*h^2+a*h+c=w*p:=by
 have m:=congrArg (residue 128 i) e
 rw[residue_add,residue_add,fq5,fq5,fq5,
  f,d,g,n,mul_assoc,mul_assoc,mul_assoc, <- mul_add, <- mul_add] at m
 have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) m
 have r:b*h^2+a*h+c=w*p:=by
  have o:(b*h^2+a*h+c)^(2^7)=(w*p)^(2^7):=by
   rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow]
   exact s
  have z:(b*h^2+a*h+c-w*p)^(2^7)=0:=by
   rw[sub_pow_char_pow _ _ 7,o,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
 exact r
private lemma wm[PerfectRing F 2](η:BF64 →+* F)
    {m k n t s r W p e U:F[X]}
    (Q:m.natDegree<=1980)(P:k.natDegree<=1980)(O:n.natDegree<=1980)
    (T:t.natDegree<=1980)(S:s.natDegree<=1980)(R:r.natDegree<=1980)
    (lo:20608<=U.natDegree)(wn:W≠0)(J:IsCoprime e p)
    (hi:U.natDegree<=25408)(top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))
    (E:m*(linear η Kl)^2+k*linear η Kl+n=W*e^128)
    (G:t*(linear η Kl)^2+s*linear η Kl+r=W*U)
    (eu:U=linear η Cz*e^128+p^128)
    :False:=by
  let y:=linear η abh
  let h:=linear η abF
  let l:=linear η Cz
  have dy:y.natDegree<=64:=ujC η abh 6 oQ
  have M:h.natDegree=128:=Kt η abF 7 oQ (by decide+kernel)
  have dl:l.natDegree<=64:=ujC η Cz 6 oQ
  have I:(2:F[X])=0:=CharTwo.two_eq_zero
  have g:(linear η Kl)^2=y^2+(h^2)^128:=by
    rw[ukN.split η,add_pow_char];ring
  let x:=n+k*y+m*y^2
  let f:=t+l*m
  let d:=s+l*k
  let C:=r+l*n+d*y+f*y^2
  have V:x.natDegree<=2108:=by
    apply(natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le oT ?_)) ?_
    ·exact natDegree_mul_le.trans oT
    ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have L:f.natDegree<=2044:=
    (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
  have K:d.natDegree<=2044:=
    (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
  have wa:C.natDegree<=2172:=by
    apply(natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    ·exact(natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
    ·exact natDegree_mul_le.trans oT
    ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have o:m*(h^2)^128+k*h^128+x=W*e^128:=by
    rw[g,ukN.split η] at E
    unfold x;change m*(y^2+(h^2)^128)+k*(y+h^128)+n=W*e^128 at E
    linear_combination E
  have H:f*(h^2)^128+d*h^128+C=W*p^128:=by
    rw[g,ukN.split η,eu] at G
    change t*(y^2+(h^2)^128)+s*(y+h^128)+r=W*(l*e^128+p^128) at G
    unfold f d C
    linear_combination G+l*o+(l*W*e^128)*I
  let i:=W.natDegree%128
  obtain⟨a,ea,da⟩:=u8h i m
  obtain⟨b,eb,db⟩:=u8h i k
  obtain⟨c,ec,dc⟩:=u8h i x
  obtain⟨A,eA,dA⟩:=u8h i f
  obtain⟨B,eB,dB⟩:=u8h i d
  obtain⟨D,eD,dD⟩:=u8h i C
  obtain⟨w,ew,dw⟩:=u8h i W
  have N:w≠0:=by
    intro z
    have q:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
    have j:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
      rw[coeff_residue,ite_eq_left rfl]
    rw[ew,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero,coeff_zero] at j
    exact q j.symm
  have u:=we o ea eb ec ew
  have v:=we H eA eB eD ew
  obtain ge|gp:=le_total p.natDegree e.natDegree
  ·exact wi J N oT oT ge oT oT oT
     oT oT oT M u v
  exact wi J.symm N oT oT gp oT oT oT
    oT oT oT M v u
variable {S:Source F}{p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η Kl
local notation "Lo" => linear η Cz
attribute [local irreducible] linear
private lemma wj[PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)
    (J:20608<=S.U.natDegree)(K:S.e.natDegree<=198)(L:p.natDegree<=198)
    (I:S.U.natDegree<=25408)
    {j h g d c b:F[X]}
    (m:j.natDegree<=1980)(l:h.natDegree<=1980)(k:g.natDegree<=1980)
    (q:d.natDegree<=1980)(o:c.natDegree<=1980)(n:b.natDegree<=1980)
    (r:(j*Hi^2+h*Hi+g)*S.U=(d*Hi^2+c*Hi+b)*S.e^S.ℓ):
    j=0/\h=0/\g=0/\d=0/\c=0/\b=0:=by
  have H:S.e^S.ℓ∣j*Hi^2+h*Hi+g:=
    f.redU.symm.dvd_of_dvd_mul_right ⟨d*Hi^2+c*Hi+b,by rw[r,mul_comm]⟩
  obtain⟨W,hw⟩ := H
  rw[mul_comm (S.e^S.ℓ)] at hw
  have C:d*Hi^2+c*Hi+b=W*S.U:=by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw[<- r,hw];ring
  have x:(Hi).natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
  have D:Hi≠0:=by intro z;rw[z,natDegree_zero] at x;omega
  by_cases G:W=0
  · have w (a2 a1 a0:F[X])(d2:a2.natDegree<=1980)(d1:a1.natDegree<=1980)(d0:a0.natDegree<=1980)
        (he:a2*Hi^2+a1*Hi+a0=0):a2=0/\a1=0/\a0=0:=by
      have t:a2=0:=by
        by_contra y
        have top:32768<=(a2*Hi^2).natDegree:=by
          rw[natDegree_mul y (pow_ne_zero 2 D),natDegree_pow,x];omega
        have E:(a1*Hi+a0).natDegree<=18364:=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
        have a:(a1*Hi+a0).natDegree < (a2*Hi^2).natDegree:=by omega
        have B:=natDegree_add_eq_left_of_natDegree_lt a
        rw[show a2*Hi^2+(a1*Hi+a0)=0 by linear_combination he,natDegree_zero] at B
        omega
      rw[t,zero_mul,zero_add] at he
      have s:a1=0:=by
        by_contra y
        have a:a0.natDegree < (a1*Hi).natDegree:=by rw[natDegree_mul y D,x];omega
        have B:=natDegree_add_eq_left_of_natDegree_lt a
        rw[he,natDegree_zero,natDegree_mul y D,x] at B
        omega
      rw[s,zero_mul,zero_add] at he
      exact⟨t,s,he⟩
    rw[G,zero_mul] at hw C
    obtain⟨a2,a1,a0⟩ := w j h g m l k hw
    obtain⟨b2,b1,b0⟩ := w d c b q o n C
    exact⟨a2,a1,a0,b2,b1,b0⟩
  rw[f.len] at hw
  have A:IsCoprime S.e p:=by
    obtain⟨u,v,r⟩:=f.red
    rw[f.ej] at r
    refine⟨u*Hi+v,u,?_⟩
    linear_combination r
  exact False.elim (wm η m l k q o n J G A I f.top hw C
    (by rw[f.eu,f.len]))
lemma lKT[PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)
    (G:20992<=S.U.natDegree)(E:S.U.natDegree < 25088):
    Pb S ((32768+S.U.natDegree+10*(S.U.natDegree/128))/5):=by
  let c:=S.U.natDegree/128
  have t:=f.top
  have y:c<=195:=by unfold c;omega
  have m:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
  have A:S.e.natDegree<=195:=by omega
  have D:p.natDegree<=195:=by omega
  have l:(Hi).natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
  have k:=f.u4e l oQ c m
  by_contra s
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 3×Bool×Fin (10*c+1)):F[X]:=
    Hi^z.1.val*pick S.U (S.e^S.ℓ) z.2.1*Polynomial.X^z.2.2.val
  have v (z):GQ S 2 S.ℓ (2*c+10*c) (B z):=by
    have u:GQ S 2 0 (2*c) (Hi^z.1.val):=by
      have q:=(k.1.pow (2-z.1.val)).mul (k.2.pow z.1.val)
      have o:z.1.val<=2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel o] at q
      exact q
    have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((u.mul b).shift z.2.2.val).raise oT
  have top (z):(B z).natDegree<=32768+S.U.natDegree+10*c:=by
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
    have n:(∑ z,C (w z)*B z)=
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
    rw[n] at z
    have d (i:Fin 3)(j:Bool):(r i j).natDegree<=1980:=(arF _).trans oT
    have g:(2:F[X])=0:=CharTwo.two_eq_zero
    obtain⟨a2,a1,a0,b2,b1,b0⟩ := wj η f oT oT oT oT
      (d 2 true) (d 1 true) (d 0 true) (d 2 false) (d 1 false) (d 0 false)
      (by linear_combination z-((r 2 false*Hi^2+r 1 false*Hi+r 0 false)*S.e^S.ℓ)*g)
    have x: ∀ (i:Fin 3)(j:Bool),r i j=0:=by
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
    exact row_zero _ (x i j) t
  have a:(2*c+10*c+1)*5 < Fintype.card (Fin 3×Bool×Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain⟨q,hq,dq,jS⟩ := atq S B 2 S.ℓ (2*c+10*c) 5 _ v top h
    (by rw[f.len];decide) a
  exact s ⟨5,by decide,q,hq,by unfold c at *;omega,jS⟩
lemma gcb[PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)
    (x:20608<=S.U.natDegree)(u:S.U.natDegree<=25408):
    Pb S ((32768+S.U.natDegree+10*(S.U.natDegree/128))/5):=by
  let c:=S.U.natDegree/128
  have t:=f.top
  have G:c<=198:=by unfold c;omega
  have m:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
  have n:S.e.natDegree<=198:=by omega
  have o:p.natDegree<=198:=by omega
  have l:(Hi).natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
  have k:=f.u4e l oQ c m
  by_contra y
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 3×Bool×Fin (10*c+1)):F[X]:=
    Hi^z.1.val*pick S.U (S.e^S.ℓ) z.2.1*Polynomial.X^z.2.2.val
  have D (z):GQ S 2 S.ℓ (2*c+10*c) (B z):=by
    have A:GQ S 2 0 (2*c) (Hi^z.1.val):=by
      have q:=(k.1.pow (2-z.1.val)).mul (k.2.pow z.1.val)
      have v:z.1.val<=2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel v] at q
      exact q
    have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((A.mul b).shift z.2.2.val).raise oT
  have top (z):(B z).natDegree<=32768+S.U.natDegree+10*c:=by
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
    have s:(∑ z,C (w z)*B z)=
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
    rw[s] at z
    have d (i:Fin 3)(j:Bool):(r i j).natDegree<=1980:=(arF _).trans oT
    have g:(2:F[X])=0:=CharTwo.two_eq_zero
    obtain⟨a2,a1,a0,b2,b1,b0⟩ := wj η f x n o u
      (d 2 true) (d 1 true) (d 0 true) (d 2 false) (d 1 false) (d 0 false)
      (by linear_combination z-((r 2 false*Hi^2+r 1 false*Hi+r 0 false)*S.e^S.ℓ)*g)
    have E: ∀ (i:Fin 3)(j:Bool),r i j=0:=by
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
    exact row_zero _ (E i j) t
  have a:(2*c+10*c+1)*5 < Fintype.card (Fin 3×Bool×Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain⟨q,hq,dq,jS⟩ := atq S B 2 S.ℓ (2*c+10*c) 5 _ D top h
    (by rw[f.len];decide) a
  exact y ⟨5,by decide,q,hq,by unfold c at *;omega,jS⟩
private lemma wf{a b c h:F[X]}(d:a≠0)
 (db:b.natDegree<=17)(k:c.natDegree<=17)(f:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by
 have g:h≠0:=wd oT
 have e:=natDegree_mul d (pow_ne_zero 2 g)
 rw[natDegree_pow,f] at e
 have j:(b*h).natDegree<=145:=natDegree_mul_le.trans oT
 rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt oT)]
 omega
private lemma wg{a b c A B D h w e p:F[X]}
 (K:IsCoprime e p)(x:w≠0)
 (lo:163<=e.natDegree)(hi:e.natDegree<=204)(S:p.natDegree<=e.natDegree)
 (da:a.natDegree<=17)(db:b.natDegree<=17)(dc:c.natDegree<=17)
 (dA:A.natDegree<=17)(W:B.natDegree<=17)(i:D.natDegree<=17)
 (L:h.natDegree=128)
 (n:a*h^2+b*h+c=w*e)(m:A*h^2+B*h+D=w*p):False:=by
 have O:e≠0:=wd oT
 have y:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
    (show b.natDegree+h.natDegree<=145 by omega)) oT)
  rw[z,zero_mul,zero_add] at n
  rw[n,natDegree_mul x O] at t;omega
 have sz:=wf y db dc L
 rw[n,natDegree_mul x O] at sz
 have P:A.natDegree<=a.natDegree:=by
  by_cases z:A=0
  ·simp[z]
  have v:=wf z W i L
  rw[m] at v
  have t:=natDegree_mul_le (p:=w) (q:=p)
  omega
 let M:=a*B-A*b
 let N:=a*D-A*c
 let Q:=b*D-B*c
 have dm:M.natDegree<=a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) (natDegree_mul_le.trans oT))
 have dn:N.natDegree<=a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) (natDegree_mul_le.trans oT))
 have dq:Q.natDegree<=34:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) (natDegree_mul_le.trans oT))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*m-A*n
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*m-(A*h+B)*n
 have j:M*Q=N^2:=by
  by_contra ne
  have J:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have wc:=natDegree_le_of_dvd J (sub_ne_zero.mpr ne)
  have C:(M*Q-N^2).natDegree<=a.natDegree+51:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans oT) (by rw[natDegree_pow];omega))
  omega
 have R:M≠0:=by
  intro z
  rw[z,zero_mul] at j
  rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero j.symm] at r
  have u:=(mul_eq_zero.mp r.symm).resolve_left x
  have dv:e∣a:=K.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv y
  omega
 let U:=M*(a*h+b)-N*a
 let V:=M*(A*h+B)-N*A
 have H:p*U=e*V:=by
  apply mul_left_cancel₀ x
  unfold U V
  linear_combination j-M*t+N*r
 have un:U≠0:=by
  intro z
  have hn:h≠0:=wd oT
  have d:=natDegree_mul y hn
  have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have G:a*h+b≠0:=wd oT
  have T:=natDegree_mul R G
  have wa:=natDegree_mul_le (p:=N) (q:=a)
  rw[sub_eq_zero.mp z] at T
  omega
 let f:=M*(a*h+b)^2+Q*a^2
 let g:=M*(A*h+B)^2+Q*A^2
 have s:(2:F[X])=0:=CharTwo.two_eq_zero
 have o:U^2=M*f:=by
  unfold U f
  rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N a,<-j];ring
 have I:V^2=M*g:=by
  unfold V g
  rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N A,<-j];ring
 have G:f≠0:=by intro q;apply pow_ne_zero 2 un;rw[o,q,mul_zero]
 have l:p^2*f=e^2*g:=by
  apply mul_left_cancel₀ R
  rw[mul_left_comm,<-o,mul_left_comm M,<-I,<-mul_pow,<-mul_pow,H]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow K
 have E:e^2∣f:=pc.dvd_of_dvd_mul_left ⟨g,l⟩
 have k:=natDegree_le_of_dvd E G
 rw[natDegree_pow] at k
 have wb:(a*h+b).natDegree<=145:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans oT) oT)
 have C:f.natDegree<=324:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega
private lemma wl[PerfectRing F 2](η:BF64 →+* F)
    {m k n t s r W p e U:F[X]}
    (Q:m.natDegree<=2040)(P:k.natDegree<=2040)(O:n.natDegree<=2040)
    (T:t.natDegree<=2040)(S:s.natDegree<=2040)(R:r.natDegree<=2040)
    (lo:20864<=U.natDegree)(wn:W≠0)(J:IsCoprime e p)
    (hi:U.natDegree<=26239)(top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))
    (E:m*(linear η Kl)^2+k*linear η Kl+n=W*e^128)
    (G:t*(linear η Kl)^2+s*linear η Kl+r=W*U)
    (eu:U=linear η Cz*e^128+p^128)
    :False:=by
  let y:=linear η abh
  let h:=linear η abF
  let l:=linear η Cz
  have dy:y.natDegree<=64:=ujC η abh 6 oQ
  have M:h.natDegree=128:=Kt η abF 7 oQ (by decide+kernel)
  have dl:l.natDegree<=64:=ujC η Cz 6 oQ
  have I:(2:F[X])=0:=CharTwo.two_eq_zero
  have g:(linear η Kl)^2=y^2+(h^2)^128:=by
    rw[ukN.split η,add_pow_char];ring
  let x:=n+k*y+m*y^2
  let f:=t+l*m
  let d:=s+l*k
  let C:=r+l*n+d*y+f*y^2
  have V:x.natDegree<=2168:=by
    apply(natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le oT ?_)) ?_
    ·exact natDegree_mul_le.trans oT
    ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have L:f.natDegree<=2104:=
    (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
  have K:d.natDegree<=2104:=
    (natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
  have wa:C.natDegree<=2232:=by
    apply(natDegree_add_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    ·exact(natDegree_add_le _ _).trans (max_le oT (natDegree_mul_le.trans oT))
    ·exact natDegree_mul_le.trans oT
    ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have o:m*(h^2)^128+k*h^128+x=W*e^128:=by
    rw[g,ukN.split η] at E
    unfold x;change m*(y^2+(h^2)^128)+k*(y+h^128)+n=W*e^128 at E
    linear_combination E
  have H:f*(h^2)^128+d*h^128+C=W*p^128:=by
    rw[g,ukN.split η,eu] at G
    change t*(y^2+(h^2)^128)+s*(y+h^128)+r=W*(l*e^128+p^128) at G
    unfold f d C
    linear_combination G+l*o+(l*W*e^128)*I
  let i:=W.natDegree%128
  obtain⟨a,ea,da⟩:=u8h i m
  obtain⟨b,eb,db⟩:=u8h i k
  obtain⟨c,ec,dc⟩:=u8h i x
  obtain⟨A,eA,dA⟩:=u8h i f
  obtain⟨B,eB,dB⟩:=u8h i d
  obtain⟨D,eD,dD⟩:=u8h i C
  obtain⟨w,ew,dw⟩:=u8h i W
  have N:w≠0:=by
    intro z
    have q:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
    have j:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
      rw[coeff_residue,ite_eq_left rfl]
    rw[ew,z,zero_pow (by decide:(128:ℕ)≠0),mul_zero,coeff_zero] at j
    exact q j.symm
  have u:=we o ea eb ec ew
  have v:=we H eA eB eD ew
  obtain ge|gp:=le_total p.natDegree e.natDegree
  ·exact wg J N oT oT ge oT oT oT
     oT oT oT M u v
  exact wg J.symm N oT oT gp oT oT oT
    oT oT oT M v u
private lemma wk[PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)
    (J:20864<=S.U.natDegree)(K:S.e.natDegree<=204)(L:p.natDegree<=204)
    (I:S.U.natDegree<=26239)
    {j h g d c b:F[X]}
    (m:j.natDegree<=2040)(l:h.natDegree<=2040)(k:g.natDegree<=2040)
    (q:d.natDegree<=2040)(o:c.natDegree<=2040)(n:b.natDegree<=2040)
    (r:(j*Hi^2+h*Hi+g)*S.U=(d*Hi^2+c*Hi+b)*S.e^S.ℓ):
    j=0/\h=0/\g=0/\d=0/\c=0/\b=0:=by
  have H:S.e^S.ℓ∣j*Hi^2+h*Hi+g:=
    f.redU.symm.dvd_of_dvd_mul_right ⟨d*Hi^2+c*Hi+b,by rw[r,mul_comm]⟩
  obtain⟨W,hw⟩ := H
  rw[mul_comm (S.e^S.ℓ)] at hw
  have C:d*Hi^2+c*Hi+b=W*S.U:=by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
    rw[<- r,hw];ring
  have x:(Hi).natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
  have D:Hi≠0:=by intro z;rw[z,natDegree_zero] at x;omega
  by_cases G:W=0
  · have w (a2 a1 a0:F[X])(d2:a2.natDegree<=2040)(d1:a1.natDegree<=2040)(d0:a0.natDegree<=2040)
        (he:a2*Hi^2+a1*Hi+a0=0):a2=0/\a1=0/\a0=0:=by
      have t:a2=0:=by
        by_contra y
        have top:32768<=(a2*Hi^2).natDegree:=by
          rw[natDegree_mul y (pow_ne_zero 2 D),natDegree_pow,x];omega
        have E:(a1*Hi+a0).natDegree<=18424:=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans oT) oT)
        have a:(a1*Hi+a0).natDegree < (a2*Hi^2).natDegree:=by omega
        have B:=natDegree_add_eq_left_of_natDegree_lt a
        rw[show a2*Hi^2+(a1*Hi+a0)=0 by linear_combination he,natDegree_zero] at B
        omega
      rw[t,zero_mul,zero_add] at he
      have s:a1=0:=by
        by_contra y
        have a:a0.natDegree < (a1*Hi).natDegree:=by rw[natDegree_mul y D,x];omega
        have B:=natDegree_add_eq_left_of_natDegree_lt a
        rw[he,natDegree_zero,natDegree_mul y D,x] at B
        omega
      rw[s,zero_mul,zero_add] at he
      exact⟨t,s,he⟩
    rw[G,zero_mul] at hw C
    obtain⟨a2,a1,a0⟩ := w j h g m l k hw
    obtain⟨b2,b1,b0⟩ := w d c b q o n C
    exact⟨a2,a1,a0,b2,b1,b0⟩
  rw[f.len] at hw
  have A:IsCoprime S.e p:=by
    obtain⟨u,v,r⟩:=f.red
    rw[f.ej] at r
    refine⟨u*Hi+v,u,?_⟩
    linear_combination r
  exact False.elim (wl η m l k q o n J G A I f.top hw C
    (by rw[f.eu,f.len]))
lemma iIW[PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)
    (x:20864<=S.U.natDegree)(u:S.U.natDegree<=26239):
    Pb S ((32768+S.U.natDegree+10*(S.U.natDegree/128))/5):=by
  let c:=S.U.natDegree/128
  have t:=f.top
  have G:c<=204:=by unfold c;omega
  have m:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
  have n:S.e.natDegree<=204:=by omega
  have o:p.natDegree<=204:=by omega
  have l:(Hi).natDegree=16384:=Kt η Kl 14 uhw.1 uhw.2
  have k:=f.u4e l oQ c m
  by_contra y
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  let B (z:Fin 3×Bool×Fin (10*c+1)):F[X]:=
    Hi^z.1.val*pick S.U (S.e^S.ℓ) z.2.1*Polynomial.X^z.2.2.val
  have D (z):GQ S 2 S.ℓ (2*c+10*c) (B z):=by
    have A:GQ S 2 0 (2*c) (Hi^z.1.val):=by
      have q:=(k.1.pow (2-z.1.val)).mul (k.2.pow z.1.val)
      have v:z.1.val<=2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel v] at q
      exact q
    have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((A.mul b).shift z.2.2.val).raise oT
  have top (z):(B z).natDegree<=32768+S.U.natDegree+10*c:=by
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
    have s:(∑ z,C (w z)*B z)=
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
    rw[s] at z
    have d (i:Fin 3)(j:Bool):(r i j).natDegree<=2040:=(arF _).trans oT
    have g:(2:F[X])=0:=CharTwo.two_eq_zero
    obtain⟨a2,a1,a0,b2,b1,b0⟩ := wk η f x n o u
      (d 2 true) (d 1 true) (d 0 true) (d 2 false) (d 1 false) (d 0 false)
      (by linear_combination z-((r 2 false*Hi^2+r 1 false*Hi+r 0 false)*S.e^S.ℓ)*g)
    have E: ∀ (i:Fin 3)(j:Bool),r i j=0:=by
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
    exact row_zero _ (E i j) t
  have a:(2*c+10*c+1)*5 < Fintype.card (Fin 3×Bool×Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain⟨q,hq,dq,jS⟩ := atq S B 2 S.ℓ (2*c+10*c) 5 _ D top h
    (by rw[f.len];decide) a
  exact y ⟨5,by decide,q,hq,by unfold c at *;omega,jS⟩
