import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.JPaint65
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.uAoE
open Polynomial ucw uoI ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma uAVm {a:F[X]}(b:0<a.natDegree):a≠0:=by intro z;rw[z,natDegree_zero] at b;omega
private lemma lead74 {a b c h:F[X]}(d:a≠0)(db:b.natDegree<=16)(j:c.natDegree<=16)(f:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by have g:h≠0:=uAVm (by omega);have e:=natDegree_mul d (pow_ne_zero 2 g);rw[natDegree_pow,f] at e;have i:(b*h).natDegree<=144:=natDegree_mul_le.trans (by omega);rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega))];omega
private lemma uA85 {a b c A B D h w e p:F[X]}(x:IsCoprime e p)(k:w≠0)(lo:161<=e.natDegree)(hi:e.natDegree<=198)(ae:p.natDegree<=e.natDegree)(da:a.natDegree<=16)(db:b.natDegree<=16)(dc:c.natDegree<=16)(dA:A.natDegree<=16)(dB:B.natDegree<=16)(dD:D.natDegree<=16)(y:h.natDegree=128)(i:a*h^2+b*h+c=w*e)(l:A*h^2+B*h+D=w*p):False:=by
 have en:e≠0:=uAVm (by omega)
 have m:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
    (show b.natDegree+h.natDegree<=144 by omega)) (by omega))
  rw[z,zero_mul,zero_add] at i;rw[i,natDegree_mul k en] at t;omega
 have sz:=lead74 m db dc y;rw[i,natDegree_mul k en] at sz
 have lead:A.natDegree<=a.natDegree:=by
  by_cases z:A=0
  .simp[z]
  have v:=lead74 z dB dD y;rw[l] at v;have t:=natDegree_mul_le (p:=w) (q:=p);omega
 let M:=a*B-A*b;let N:=a*D-A*c;let Q:=b*D-B*c
 have dm:M.natDegree<=a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dn:N.natDegree<=a.natDegree+16:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dq:Q.natDegree<=32:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*l-A*i
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*l-(A*h+B)*i
 have g:M*Q=N^2:=by
  by_contra ne
  have sub:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have ah:=natDegree_le_of_dvd sub (sub_ne_zero.mpr ne)
  have cap:(M*Q-N^2).natDegree<=a.natDegree+48:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
 have mn:M≠0:=by
  intro z;rw[z,zero_mul] at g;rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero g.symm] at r;have u:=(mul_eq_zero.mp r.symm).resolve_left k;have dv:e∣a:=x.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv m;omega
 let U:=M*(a*h+b)-N*a;let V:=M*(A*h+B)-N*A
 have ac:p*U=e*V:=by
  apply mul_left_cancel₀ k;unfold U V;linear_combination g-M*t+N*r
 have un:U≠0:=by
  intro z;have hn:h≠0:=uAVm (by omega)
  have d:=natDegree_mul m hn;have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have n:a*h+b≠0:=uAVm (by omega)
  have d0:=natDegree_mul mn n;have af:=natDegree_mul_le (p:=N) (q:=a);rw[sub_eq_zero.mp z] at d0;omega
 let f:=M*(a*h+b)^2+Q*a^2;let j:=M*(A*h+B)^2+Q*A^2;have s:(2:F[X])=0:=CharTwo.two_eq_zero
 have o:U^2=M*f:=by
  unfold U f;rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N a,<-g];ring
 have ad:V^2=M*j:=by
  unfold V j;rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N A,<-g];ring
 have n:f≠0:=by intro q;apply pow_ne_zero 2 un;rw[o,q,mul_zero]
 have aa:p^2*f=e^2*j:=by
  apply mul_left_cancel₀ mn;rw[mul_left_comm,<-o,mul_left_comm M,<-ad,<-mul_pow,<-mul_pow,ac]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow x;have ab:e^2∣f:=pc.dvd_of_dvd_mul_left ⟨j,aa⟩;have bound:=natDegree_le_of_dvd ab n;rw[natDegree_pow] at bound
 have ag:(a*h+b).natDegree<=144:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have cap:f.natDegree<=320:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega
lemma uAeP (i:ℕ)(p q:F[X]) :
    residue 128 i (p * q ^ 128) = residue 128 i p * q ^ 128:=by
  ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
  . apply Finset.sum_congr rfl
    rintro ⟨u,v⟩ mem;have a:u + v = n:=Finset.mem_antidiagonal.mp mem;dsimp only
    by_cases z : (q ^ 128).coeff v = 0
    . rw[z,mul_zero,mul_zero]
    obtain ⟨k,hk,_⟩:=uiL q 7 v (by simpa using z)
    norm_num at hk;rw[coeff_residue,ite_eq_left (show u % 128 = i by omega)]
  . symm
    apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u + v = n:=Finset.mem_antidiagonal.mp mem;dsimp only
    by_cases z : (q ^ 128).coeff v = 0
    . rw[z,mul_zero]
    obtain ⟨k,hk,_⟩:=uiL q 7 v (by simpa using z)
    norm_num at hk;rw[coeff_residue,ite_eq_right (show u % 128 ≠ i by omega),zero_mul]
private lemma uDH5 [PerfectRing F 2](i:ℕ)(p:F[X]) :
    ∃ q:F[X],residue 128 i p = Polynomial.X ^ i * q ^ 128:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a + b,by rw[residue_add,ea,eb,show (128:ℕ) = 2 ^ 7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c =>
    by_cases e:n % 128 = i
    . have h:residue 128 i (monomial n c) = monomial n c:=by
        ext j
        by_cases k:n = j
        . subst j;simp[coeff_residue,e]
        . simp[coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[7]) c;have d:z ^ 128 = c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7;refine ⟨C z * Polynomial.X ^ (n / 128),?_⟩
      rw[h,<- C_mul_X_pow_eq_monomial,mul_pow,<- map_pow,d,<- pow_mul,mul_left_comm,<- pow_add,
        show i + n / 128 * 128 = n by omega]
    . refine ⟨0,?_⟩
      rw[zero_pow (by decide : (128:ℕ) ≠ 0),mul_zero]
      ext j
      by_cases k:n = j
      . subst j;simp[coeff_residue,e]
      . simp[coeff_residue,coeff_monomial,k]
lemma u8h [PerfectRing F 2](i:ℕ)(p:F[X]) :
    ∃ q:F[X],residue 128 i p = Polynomial.X ^ i * q ^ 128 /\ 128 * q.natDegree <= p.natDegree:=by
  obtain ⟨q,e⟩:=uDH5 i p;refine ⟨q,e,?_⟩
  by_cases a:q = 0
  . simp[a]
  have bound : (residue 128 i p).natDegree <= p.natDegree:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
  rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
    natDegree_X_pow,natDegree_pow] at bound
  omega
private lemma uBCP {f d g W p h b a c w:F[X]} {i:ℕ}(e:f * (h ^ 2) ^ 128 + d * h ^ 128 + g = W * p ^ 128)(l:residue 128 i f = Polynomial.X ^ i * b ^ 128)(k:residue 128 i d = Polynomial.X ^ i * a ^ 128)(m:residue 128 i g = Polynomial.X ^ i * c ^ 128)(n:residue 128 i W = Polynomial.X ^ i * w ^ 128) :
    b * h ^ 2 + a * h + c = w * p:=by
  have j:=congrArg (residue 128 i) e
  rw[residue_add,residue_add,uAeP,uAeP,uAeP,
    l,k,m,n,mul_assoc,mul_assoc,mul_assoc,<- mul_add,<- mul_add] at j
  have s:=mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F))) j
  have r:b * h ^ 2 + a * h + c = w * p:=by
    have o : (b * h ^ 2 + a * h + c) ^ (2 ^ 7) = (w * p) ^ (2 ^ 7):=by
      rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow];exact s
    have z : (b * h ^ 2 + a * h + c - w * p) ^ (2 ^ 7) = 0:=by
      rw[sub_pow_char_pow _ _ 7,o,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)
  exact r
private lemma uDAV [PerfectRing F 2](η:BF64 →+* F)
    {f d k o n m W p e U:F[X]}(aj:f.natDegree <= 1980)(ai:d.natDegree <= 1980)(ah:k.natDegree <= 1980)(am:o.natDegree <= 1980)(al:n.natDegree <= 1980)(ak:m.natDegree <= 1980)(lo : 20608 <= U.natDegree)(wn:W ≠ 0)(cp:IsCoprime e p)(hi:U.natDegree<=25408)(top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))(s:f * (linear η high5) ^ 2 + d * linear η high5 + k = W * e ^ 128)(t:o * (linear η high5) ^ 2 + n * linear η high5 + m = W * U)(eu:U = linear η low5 * e ^ 128 + p ^ 128)
    : False:=by
  let y:=linear η base52;let h:=linear η top52;let l:=linear η low5;have dy:y.natDegree <= 64:=ujC η base52 6 (by decide)
  have dh:h.natDegree = 128:=udv η top52 7 (by decide) (by decide +kernel)
  have dl:l.natDegree <= 64:=ujC η low5 6 (by decide)
  have ae : (2:F[X]) = 0:=CharTwo.two_eq_zero
  have x : (linear η high5) ^ 2 = y ^ 2 + (h ^ 2) ^ 128:=by
    rw[ukN.split η,add_pow_char];ring
  let q:=k + d * y + f * y ^ 2;let j:=o + l * f;let g:=n + l * d;let r:=m + l * k + g * y + j * y ^ 2
  have an:q.natDegree <= 2108:=by
    apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
    . exact natDegree_mul_le.trans (by omega)
    . exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have ag:j.natDegree <= 2044 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have af:g.natDegree <= 2044 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have ao:r.natDegree <= 2172:=by
    apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    . exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    . exact natDegree_mul_le.trans (by omega)
    . exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have ab:f * (h ^ 2) ^ 128 + d * h ^ 128 + q = W * e ^ 128:=by
    rw[x,ukN.split η] at s;unfold q;change f * (y ^ 2 + (h ^ 2) ^ 128) + d * (y + h ^ 128) + k = W * e ^ 128 at s
    linear_combination s
  have ad:j * (h ^ 2) ^ 128 + g * h ^ 128 + r = W * p ^ 128:=by
    rw[x,ukN.split η,eu] at t;change o * (y ^ 2 + (h ^ 2) ^ 128) + n * (y + h ^ 128) + m = W * (l * e ^ 128 + p ^ 128) at t;unfold j g r;linear_combination t + l * ab + (l * W * e ^ 128) * ae
  let i:=W.natDegree%128;obtain ⟨a,ea,da⟩:=u8h i f;obtain ⟨b,eb,db⟩:=u8h i d;obtain ⟨c,ec,dc⟩:=u8h i q;obtain ⟨A,eA,dA⟩:=u8h i j;obtain ⟨B,eB,dB⟩:=u8h i g;obtain ⟨D,eD,dD⟩:=u8h i r;obtain ⟨w,ew,dw⟩:=u8h i W
  have nz:w≠0:=by
    intro z;have ac:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
    have aa:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
      rw[coeff_residue,ite_eq_left rfl]
    rw[ew,z,zero_pow (by decide : (128:ℕ)≠0),mul_zero,coeff_zero] at aa
    exact ac aa.symm
  have u:=uBCP ab ea eb ec ew;have v:=uBCP ad eA eB eD ew;obtain ge|gp:=le_total p.natDegree e.natDegree
  .exact uA85 cp nz (by omega) (by omega) ge (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) dh u v
  exact uA85 cp.symm nz (by omega) (by omega) gp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) dh v u
variable {S:Source F} {p:F[X]}(η:BF64 →+* F)
local notation "Hi" => linear η high5
local notation "Lo" => linear η low5
attribute [local irreducible] linear
private lemma uAib [PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)(lo : 20608 <= S.U.natDegree)(de:S.e.natDegree <= 198)(dp:p.natDegree <= 198)(hi:S.U.natDegree <= 25408)
    {h g d c b a:F[X]}(r:h.natDegree <= 1980)(q:g.natDegree <= 1980)(o:d.natDegree <= 1980)(w:c.natDegree <= 1980)(t:b.natDegree <= 1980)(s:a.natDegree <= 1980)(i : (h * Hi ^ 2 + g * Hi + d) * S.U = (c * Hi ^ 2 + b * Hi + a) * S.e ^ S.ℓ) :
    h = 0 /\ g = 0 /\ d = 0 /\ c = 0 /\ b = 0 /\ a = 0:=by
  have ex:S.e ^ S.ℓ ∣ h * Hi ^ 2 + g * Hi + d :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨c * Hi ^ 2 + b * Hi + a,by rw[i,mul_comm]⟩
  obtain ⟨W,hw⟩:=ex;rw[mul_comm (S.e ^ S.ℓ)] at hw
  have m:c * Hi ^ 2 + b * Hi + a = W * S.U:=by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en);rw[<- i,hw];ring
  have j : (Hi).natDegree = 16384:=udv η high5 14 uhw.1 uhw.2;have n:Hi ≠ 0:=by intro z;rw[z,natDegree_zero] at j;omega
  by_cases wn:W = 0
  . have aa (a2 a1 a0:F[X]) (d2:a2.natDegree <= 1980) (d1:a1.natDegree <= 1980) (d0:a0.natDegree <= 1980)
        (he:a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 /\ a1 = 0 /\ a0 = 0:=by
      have y:a2 = 0:=by
        by_contra nz
        have top : 32768 <= (a2 * Hi ^ 2).natDegree:=by
          rw[natDegree_mul nz (pow_ne_zero 2 n),natDegree_pow,j];omega
        have ac : (a1 * Hi + a0).natDegree <= 18364 :=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
        have k : (a1 * Hi + a0).natDegree < (a2 * Hi ^ 2).natDegree:=by omega
        have l:=natDegree_add_eq_left_of_natDegree_lt k;rw[show a2 * Hi ^ 2 + (a1 * Hi + a0) = 0 by linear_combination he,natDegree_zero] at l
        omega
      rw[y,zero_mul,zero_add] at he
      have x:a1 = 0:=by
        by_contra nz
        have k:a0.natDegree < (a1 * Hi).natDegree:=by rw[natDegree_mul nz n,j];omega
        have l:=natDegree_add_eq_left_of_natDegree_lt k;rw[he,natDegree_zero,natDegree_mul nz n,j] at l;omega
      rw[x,zero_mul,zero_add] at he;exact ⟨y,x,he⟩
    rw[wn,zero_mul] at hw m;obtain ⟨a2,a1,a0⟩:=aa h g d r q o hw;obtain ⟨b2,b1,b0⟩:=aa c b a w t s m;exact ⟨a2,a1,a0,b2,b1,b0⟩
  rw[f.len] at hw
  have ab:IsCoprime S.e p:=by
    obtain ⟨u,v,i⟩:=f.red;rw[f.ej] at i;refine ⟨u*Hi+v,u,?_⟩;linear_combination i
  exact False.elim (uDAV η r q o w t s lo wn ab hi f.top hw m
    (by rw[f.eu,f.len]))
lemma uC8x [PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)(lo : 20992 <= S.U.natDegree)(hi:S.U.natDegree < 25088) :
    Cut S ((32768 + S.U.natDegree + 10 * (S.U.natDegree / 128)) / 5):=by
  let c:=S.U.natDegree / 128;have t:=f.top;have x:c <= 195:=by unfold c;omega
  have l:max S.e.natDegree p.natDegree <= c:=by unfold c;omega
  have y:S.e.natDegree <= 195:=by omega
  have dp:p.natDegree <= 195:=by omega
  have d : (Hi).natDegree = 16384:=udv η high5 14 uhw.1 uhw.2;have ax:=f.u4e d (by decide) c l
  by_contra no
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have s (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z):=by
    have p1:Packed S 2 0 (2 * c) (Hi ^ z.1.val):=by
      have q:=(ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val);have n:z.1.val <= 2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel n] at q
      exact q
    have b:Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree <= 32768 + S.U.natDegree + 10*c:=by
    apply natDegree_mul_le.trans;apply Nat.add_le_add
    . apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      . rw[natDegree_pow,d];have:=z.1.isLt;omega
      . unfold pick;split
        . exact le_rfl
        . rw[natDegree_pow,f.len];omega
    . rw[natDegree_X_pow];have:=z.2.2.isLt;omega
  have k (w:Fin 3 × Bool × Fin (10*c+1) -> F) (hn:w ≠ 0) : (∑ z,C (w z) * B z) ≠ 0:=by
    let r (i:Fin 3) (j:Bool) : F[X]:=row (fun t=>w (i,j,t))
    have m : (∑ z,C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ:=by
      rw[Fintype.sum_prod_type];simp only[Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
      have o (i:Fin 3) (j:Bool) :
          (∑ t:Fin (10*c+1),C (w (i,j,t)) * B (i,j,t)) =
            r i j * Hi ^ i.val * pick S.U (S.e ^ S.ℓ) j:=by
        unfold r row;rw[Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro t _;unfold B;ring
      simp only[o,pick,ite_true,Bool.false_eq_true,ite_false,
        Fin.val_zero,Fin.val_one,Fin.val_two]
      ring
    intro z;rw[m] at z;have a (i:Fin 3) (j:Bool) : (r i j).natDegree <= 1980:=(row_deg _).trans (by omega)
    have h : (2:F[X]) = 0:=CharTwo.two_eq_zero
    obtain ⟨a2,a1,a0,b2,b1,b0⟩:=uAib η f (by omega) (by omega) (by omega) (by omega)
      (a 2 true) (a 1 true) (a 0 true) (a 2 false) (a 1 false) (a 0 false)
      (by linear_combination z - ((r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ) * h)
    have v : ∀ (i:Fin 3) (j:Bool),r i j = 0:=by
      intro i j
      fin_cases i <;> cases j
      . exact b0
      . exact a0
      . exact b1
      . exact a1
      . exact b2
      . exact a2
    apply hn;funext ⟨i,j,t⟩;exact row_zero _ (v i j) t
  have g : (2 * c + 10*c + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega
  obtain ⟨q,hq,dq,cut⟩:=interpolateWith S B 2 S.ℓ (2 * c + 10*c) 5 _ s top k
    (by rw[f.len];decide) g
  exact no ⟨5,by decide,q,hq,by unfold c at *;omega,cut⟩
lemma uC8x75 [PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)(x : 20608 <= S.U.natDegree)(s:S.U.natDegree <= 25408) :
    Cut S ((32768 + S.U.natDegree + 10 * (S.U.natDegree / 128)) / 5):=by
  let c:=S.U.natDegree / 128;have t:=f.top;have cm:c <= 198:=by unfold c;omega
  have l:max S.e.natDegree p.natDegree <= c:=by unfold c;omega
  have m:S.e.natDegree <= 198:=by omega
  have n:p.natDegree <= 198:=by omega
  have d : (Hi).natDegree = 16384:=udv η high5 14 uhw.1 uhw.2;have ax:=f.u4e d (by decide) c l
  by_contra no
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z):=by
    have p1:Packed S 2 0 (2 * c) (Hi ^ z.1.val):=by
      have q:=(ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val);have v:z.1.val <= 2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel v] at q
      exact q
    have b:Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree <= 32768 + S.U.natDegree + 10*c:=by
    apply natDegree_mul_le.trans;apply Nat.add_le_add
    . apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      . rw[natDegree_pow,d];have:=z.1.isLt;omega
      . unfold pick;split
        . exact le_rfl
        . rw[natDegree_pow,f.len];omega
    . rw[natDegree_X_pow];have:=z.2.2.isLt;omega
  have k (w:Fin 3 × Bool × Fin (10*c+1) -> F) (hn:w ≠ 0) : (∑ z,C (w z) * B z) ≠ 0:=by
    let r (i:Fin 3) (j:Bool) : F[X]:=row (fun t=>w (i,j,t))
    have o : (∑ z,C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ:=by
      rw[Fintype.sum_prod_type];simp only[Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
      have y (i:Fin 3) (j:Bool) :
          (∑ t:Fin (10*c+1),C (w (i,j,t)) * B (i,j,t)) =
            r i j * Hi ^ i.val * pick S.U (S.e ^ S.ℓ) j:=by
        unfold r row;rw[Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro t _;unfold B;ring
      simp only[y,pick,ite_true,Bool.false_eq_true,ite_false,
        Fin.val_zero,Fin.val_one,Fin.val_two]
      ring
    intro z;rw[o] at z;have a (i:Fin 3) (j:Bool) : (r i j).natDegree <= 1980:=(row_deg _).trans (by omega)
    have h : (2:F[X]) = 0:=CharTwo.two_eq_zero
    obtain ⟨a2,a1,a0,b2,b1,b0⟩:=uAib η f x m n s
      (a 2 true) (a 1 true) (a 0 true) (a 2 false) (a 1 false) (a 0 false)
      (by linear_combination z - ((r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ) * h)
    have zr : ∀ (i:Fin 3) (j:Bool),r i j = 0:=by
      intro i j
      fin_cases i <;> cases j
      . exact b0
      . exact a0
      . exact b1
      . exact a1
      . exact b2
      . exact a2
    apply hn;funext ⟨i,j,t⟩;exact row_zero _ (zr i j) t
  have g : (2 * c + 10*c + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega
  obtain ⟨q,hq,dq,cut⟩:=interpolateWith S B 2 S.ℓ (2 * c + 10*c) 5 _ pk top k
    (by rw[f.len];decide) g
  exact no ⟨5,by decide,q,hq,by unfold c at *;omega,cut⟩
private lemma lead74_hi {a b c h:F[X]}(d:a≠0)(db:b.natDegree<=17)(j:c.natDegree<=17)(f:h.natDegree=128):
 (a*h^2+b*h+c).natDegree=a.natDegree+256:=by have g:h≠0:=uAVm (by omega);have e:=natDegree_mul d (pow_ne_zero 2 g);rw[natDegree_pow,f] at e;have i:(b*h).natDegree<=145:=natDegree_mul_le.trans (by omega);rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt ((natDegree_add_le _ _).trans_lt (by omega))];omega
private lemma uA85_hi {a b c A B D h w e p:F[X]}(x:IsCoprime e p)(k:w≠0)(lo:163<=e.natDegree)(hi:e.natDegree<=204)(ae:p.natDegree<=e.natDegree)(da:a.natDegree<=17)(db:b.natDegree<=17)(dc:c.natDegree<=17)(dA:A.natDegree<=17)(dB:B.natDegree<=17)(dD:D.natDegree<=17)(y:h.natDegree=128)(i:a*h^2+b*h+c=w*e)(l:A*h^2+B*h+D=w*p):False:=by
 have en:e≠0:=uAVm (by omega)
 have m:a≠0:=by
  intro z
  have t:=(natDegree_add_le (b*h) c).trans (max_le (natDegree_mul_le.trans
    (show b.natDegree+h.natDegree<=145 by omega)) (by omega))
  rw[z,zero_mul,zero_add] at i;rw[i,natDegree_mul k en] at t;omega
 have sz:=lead74_hi m db dc y;rw[i,natDegree_mul k en] at sz
 have lead:A.natDegree<=a.natDegree:=by
  by_cases z:A=0
  .simp[z]
  have v:=lead74_hi z dB dD y;rw[l] at v;have t:=natDegree_mul_le (p:=w) (q:=p);omega
 let M:=a*B-A*b;let N:=a*D-A*c;let Q:=b*D-B*c
 have dm:M.natDegree<=a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dn:N.natDegree<=a.natDegree+17:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have dq:Q.natDegree<=34:=(natDegree_sub_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
 have r:M*h+N=w*(a*p-A*e):=by
  unfold M N;linear_combination a*l-A*i
 have t:N*h+Q=w*((a*h+b)*p-(A*h+B)*e):=by
  unfold N Q;linear_combination (a*h+b)*l-(A*h+B)*i
 have g:M*Q=N^2:=by
  by_contra ne
  have sub:w∣M*Q-N^2:=⟨M*((a*h+b)*p-(A*h+B)*e)-N*(a*p-A*e),by linear_combination M*t-N*r⟩
  have ah:=natDegree_le_of_dvd sub (sub_ne_zero.mpr ne)
  have cap:(M*Q-N^2).natDegree<=a.natDegree+51:=(natDegree_sub_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
  omega
 have mn:M≠0:=by
  intro z;rw[z,zero_mul] at g;rw[z,zero_mul,zero_add,eq_zero_of_pow_eq_zero g.symm] at r;have u:=(mul_eq_zero.mp r.symm).resolve_left k;have dv:e∣a:=x.dvd_of_dvd_mul_right ⟨A,by rw[sub_eq_zero.mp u,mul_comm]⟩
  have:=natDegree_le_of_dvd dv m;omega
 let U:=M*(a*h+b)-N*a;let V:=M*(A*h+B)-N*A
 have ac:p*U=e*V:=by
  apply mul_left_cancel₀ k;unfold U V;linear_combination g-M*t+N*r
 have un:U≠0:=by
  intro z;have hn:h≠0:=uAVm (by omega)
  have d:=natDegree_mul m hn;have hd:=natDegree_add_eq_left_of_natDegree_lt (show b.natDegree<(a*h).natDegree by omega)
  have n:a*h+b≠0:=uAVm (by omega)
  have d0:=natDegree_mul mn n;have af:=natDegree_mul_le (p:=N) (q:=a);rw[sub_eq_zero.mp z] at d0;omega
 let f:=M*(a*h+b)^2+Q*a^2;let j:=M*(A*h+B)^2+Q*A^2;have s:(2:F[X])=0:=CharTwo.two_eq_zero
 have o:U^2=M*f:=by
  unfold U f;rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N a,<-g];ring
 have ad:V^2=M*j:=by
  unfold V j;rw[sub_sq,s,zero_mul,zero_mul,sub_zero,mul_pow N A,<-g];ring
 have n:f≠0:=by intro q;apply pow_ne_zero 2 un;rw[o,q,mul_zero]
 have aa:p^2*f=e^2*j:=by
  apply mul_left_cancel₀ mn;rw[mul_left_comm,<-o,mul_left_comm M,<-ad,<-mul_pow,<-mul_pow,ac]
 have pc:IsCoprime (e^2) (p^2):=IsCoprime.pow x;have ab:e^2∣f:=pc.dvd_of_dvd_mul_left ⟨j,aa⟩;have bound:=natDegree_le_of_dvd ab n;rw[natDegree_pow] at bound
 have ag:(a*h+b).natDegree<=145:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have cap:f.natDegree<=324:=(natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
   (natDegree_mul_le.trans (by rw[natDegree_pow];omega)))
 omega
private lemma uDAV_hi [PerfectRing F 2](η:BF64 →+* F)
    {f d k o n m W p e U:F[X]}(aj:f.natDegree <= 2040)(ai:d.natDegree <= 2040)(ah:k.natDegree <= 2040)(am:o.natDegree <= 2040)(al:n.natDegree <= 2040)(ak:m.natDegree <= 2040)(lo : 20864 <= U.natDegree)(wn:W ≠ 0)(cp:IsCoprime e p)(hi:U.natDegree<=26239)(top:U.natDegree=max (128*e.natDegree+64) (128*p.natDegree))(s:f * (linear η high5) ^ 2 + d * linear η high5 + k = W * e ^ 128)(t:o * (linear η high5) ^ 2 + n * linear η high5 + m = W * U)(eu:U = linear η low5 * e ^ 128 + p ^ 128)
    : False:=by
  let y:=linear η base52;let h:=linear η top52;let l:=linear η low5;have dy:y.natDegree <= 64:=ujC η base52 6 (by decide)
  have dh:h.natDegree = 128:=udv η top52 7 (by decide) (by decide +kernel)
  have dl:l.natDegree <= 64:=ujC η low5 6 (by decide)
  have ae : (2:F[X]) = 0:=CharTwo.two_eq_zero
  have x : (linear η high5) ^ 2 = y ^ 2 + (h ^ 2) ^ 128:=by
    rw[ukN.split η,add_pow_char];ring
  let q:=k + d * y + f * y ^ 2;let j:=o + l * f;let g:=n + l * d;let r:=m + l * k + g * y + j * y ^ 2
  have an:q.natDegree <= 2168:=by
    apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le (by omega) ?_)) ?_
    . exact natDegree_mul_le.trans (by omega)
    . exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have ag:j.natDegree <= 2104 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have af:g.natDegree <= 2104 :=
    (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have ao:r.natDegree <= 2232:=by
    apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
    . exact (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    . exact natDegree_mul_le.trans (by omega)
    . exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have ab:f * (h ^ 2) ^ 128 + d * h ^ 128 + q = W * e ^ 128:=by
    rw[x,ukN.split η] at s;unfold q;change f * (y ^ 2 + (h ^ 2) ^ 128) + d * (y + h ^ 128) + k = W * e ^ 128 at s
    linear_combination s
  have ad:j * (h ^ 2) ^ 128 + g * h ^ 128 + r = W * p ^ 128:=by
    rw[x,ukN.split η,eu] at t;change o * (y ^ 2 + (h ^ 2) ^ 128) + n * (y + h ^ 128) + m = W * (l * e ^ 128 + p ^ 128) at t;unfold j g r;linear_combination t + l * ab + (l * W * e ^ 128) * ae
  let i:=W.natDegree%128;obtain ⟨a,ea,da⟩:=u8h i f;obtain ⟨b,eb,db⟩:=u8h i d;obtain ⟨c,ec,dc⟩:=u8h i q;obtain ⟨A,eA,dA⟩:=u8h i j;obtain ⟨B,eB,dB⟩:=u8h i g;obtain ⟨D,eD,dD⟩:=u8h i r;obtain ⟨w,ew,dw⟩:=u8h i W
  have nz:w≠0:=by
    intro z;have ac:W.coeff W.natDegree≠0:=leadingCoeff_ne_zero.mpr wn
    have aa:(residue 128 i W).coeff W.natDegree=W.coeff W.natDegree:=by
      rw[coeff_residue,ite_eq_left rfl]
    rw[ew,z,zero_pow (by decide : (128:ℕ)≠0),mul_zero,coeff_zero] at aa
    exact ac aa.symm
  have u:=uBCP ab ea eb ec ew;have v:=uBCP ad eA eB eD ew;obtain ge|gp:=le_total p.natDegree e.natDegree
  .exact uA85_hi cp nz (by omega) (by omega) ge (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) dh u v
  exact uA85_hi cp.symm nz (by omega) (by omega) gp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) dh v u
private lemma uAib_hi [PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)(lo : 20864 <= S.U.natDegree)(de:S.e.natDegree <= 204)(dp:p.natDegree <= 204)(hi:S.U.natDegree <= 26239)
    {h g d c b a:F[X]}(r:h.natDegree <= 2040)(q:g.natDegree <= 2040)(o:d.natDegree <= 2040)(w:c.natDegree <= 2040)(t:b.natDegree <= 2040)(s:a.natDegree <= 2040)(i : (h * Hi ^ 2 + g * Hi + d) * S.U = (c * Hi ^ 2 + b * Hi + a) * S.e ^ S.ℓ) :
    h = 0 /\ g = 0 /\ d = 0 /\ c = 0 /\ b = 0 /\ a = 0:=by
  have ex:S.e ^ S.ℓ ∣ h * Hi ^ 2 + g * Hi + d :=
    f.redU.symm.dvd_of_dvd_mul_right ⟨c * Hi ^ 2 + b * Hi + a,by rw[i,mul_comm]⟩
  obtain ⟨W,hw⟩:=ex;rw[mul_comm (S.e ^ S.ℓ)] at hw
  have m:c * Hi ^ 2 + b * Hi + a = W * S.U:=by
    apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en);rw[<- i,hw];ring
  have j : (Hi).natDegree = 16384:=udv η high5 14 uhw.1 uhw.2;have n:Hi ≠ 0:=by intro z;rw[z,natDegree_zero] at j;omega
  by_cases wn:W = 0
  . have aa (a2 a1 a0:F[X]) (d2:a2.natDegree <= 2040) (d1:a1.natDegree <= 2040) (d0:a0.natDegree <= 2040)
        (he:a2 * Hi ^ 2 + a1 * Hi + a0 = 0) : a2 = 0 /\ a1 = 0 /\ a0 = 0:=by
      have y:a2 = 0:=by
        by_contra nz
        have top : 32768 <= (a2 * Hi ^ 2).natDegree:=by
          rw[natDegree_mul nz (pow_ne_zero 2 n),natDegree_pow,j];omega
        have ac : (a1 * Hi + a0).natDegree <= 18424 :=
          (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
        have k : (a1 * Hi + a0).natDegree < (a2 * Hi ^ 2).natDegree:=by omega
        have l:=natDegree_add_eq_left_of_natDegree_lt k;rw[show a2 * Hi ^ 2 + (a1 * Hi + a0) = 0 by linear_combination he,natDegree_zero] at l
        omega
      rw[y,zero_mul,zero_add] at he
      have x:a1 = 0:=by
        by_contra nz
        have k:a0.natDegree < (a1 * Hi).natDegree:=by rw[natDegree_mul nz n,j];omega
        have l:=natDegree_add_eq_left_of_natDegree_lt k;rw[he,natDegree_zero,natDegree_mul nz n,j] at l;omega
      rw[x,zero_mul,zero_add] at he;exact ⟨y,x,he⟩
    rw[wn,zero_mul] at hw m;obtain ⟨a2,a1,a0⟩:=aa h g d r q o hw;obtain ⟨b2,b1,b0⟩:=aa c b a w t s m;exact ⟨a2,a1,a0,b2,b1,b0⟩
  rw[f.len] at hw
  have ab:IsCoprime S.e p:=by
    obtain ⟨u,v,i⟩:=f.red;rw[f.ej] at i;refine ⟨u*Hi+v,u,?_⟩;linear_combination i
  exact False.elim (uDAV_hi η r q o w t s lo wn ab hi f.top hw m
    (by rw[f.eu,f.len]))
lemma uC8x75_hi [PerfectRing F 2](f:Frame S 128 16384 Hi Lo p)(x : 20864 <= S.U.natDegree)(s:S.U.natDegree <= 26239) :
    Cut S ((32768 + S.U.natDegree + 10 * (S.U.natDegree / 128)) / 5):=by
  let c:=S.U.natDegree / 128;have t:=f.top;have cm:c <= 204:=by unfold c;omega
  have l:max S.e.natDegree p.natDegree <= c:=by unfold c;omega
  have m:S.e.natDegree <= 204:=by omega
  have n:p.natDegree <= 204:=by omega
  have d : (Hi).natDegree = 16384:=udv η high5 14 uhw.1 uhw.2;have ax:=f.u4e d (by decide) c l
  by_contra no
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  let B (z:Fin 3 × Bool × Fin (10*c+1)) : F[X] :=
    Hi ^ z.1.val * pick S.U (S.e ^ S.ℓ) z.2.1 * Polynomial.X ^ z.2.2.val
  have pk (z) : Packed S 2 S.ℓ (2 * c + 10*c) (B z):=by
    have p1:Packed S 2 0 (2 * c) (Hi ^ z.1.val):=by
      have q:=(ax.1.pow (2 - z.1.val)).mul (ax.2.pow z.1.val);have v:z.1.val <= 2:=by omega
      rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
        <- add_mul,Nat.sub_add_cancel v] at q
      exact q
    have b:Packed S 0 S.ℓ 0 (pick S.U (S.e ^ S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
    simpa [B] using ((p1.mul b).shift z.2.2.val).raise (by omega)
  have top (z) : (B z).natDegree <= 32768 + S.U.natDegree + 10*c:=by
    apply natDegree_mul_le.trans;apply Nat.add_le_add
    . apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ ?_
      . rw[natDegree_pow,d];have:=z.1.isLt;omega
      . unfold pick;split
        . exact le_rfl
        . rw[natDegree_pow,f.len];omega
    . rw[natDegree_X_pow];have:=z.2.2.isLt;omega
  have k (w:Fin 3 × Bool × Fin (10*c+1) -> F) (hn:w ≠ 0) : (∑ z,C (w z) * B z) ≠ 0:=by
    let r (i:Fin 3) (j:Bool) : F[X]:=row (fun t=>w (i,j,t))
    have o : (∑ z,C (w z) * B z) =
        (r 2 true * Hi ^ 2 + r 1 true * Hi + r 0 true) * S.U +
        (r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ:=by
      rw[Fintype.sum_prod_type];simp only[Fin.sum_univ_three,Fintype.sum_prod_type,Fintype.sum_bool]
      have y (i:Fin 3) (j:Bool) :
          (∑ t:Fin (10*c+1),C (w (i,j,t)) * B (i,j,t)) =
            r i j * Hi ^ i.val * pick S.U (S.e ^ S.ℓ) j:=by
        unfold r row;rw[Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro t _;unfold B;ring
      simp only[y,pick,ite_true,Bool.false_eq_true,ite_false,
        Fin.val_zero,Fin.val_one,Fin.val_two]
      ring
    intro z;rw[o] at z;have a (i:Fin 3) (j:Bool) : (r i j).natDegree <= 2040:=(row_deg _).trans (by omega)
    have h : (2:F[X]) = 0:=CharTwo.two_eq_zero
    obtain ⟨a2,a1,a0,b2,b1,b0⟩:=uAib_hi η f x m n s
      (a 2 true) (a 1 true) (a 0 true) (a 2 false) (a 1 false) (a 0 false)
      (by linear_combination z - ((r 2 false * Hi ^ 2 + r 1 false * Hi + r 0 false) * S.e ^ S.ℓ) * h)
    have zr : ∀ (i:Fin 3) (j:Bool),r i j = 0:=by
      intro i j
      fin_cases i <;> cases j
      . exact b0
      . exact a0
      . exact b1
      . exact a1
      . exact b2
      . exact a2
    apply hn;funext ⟨i,j,t⟩;exact row_zero _ (zr i j) t
  have g : (2 * c + 10*c + 1) * 5 < Fintype.card (Fin 3 × Bool × Fin (10*c+1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega
  obtain ⟨q,hq,dq,cut⟩:=interpolateWith S B 2 S.ℓ (2 * c + 10*c) 5 _ pk top k
    (by rw[f.len];decide) g
  exact no ⟨5,by decide,q,hq,by unfold c at *;omega,cut⟩
end
