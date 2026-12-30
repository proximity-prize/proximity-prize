import ProximityPrize.SubmissionBinaryLower.NarrowStart67
import ProximityPrize.SubmissionBinaryLower.P6Bill74x30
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
private lemma uCdO {m:ℕ}(b:h ≠ 0)(v:Fin (m + 1) -> F[X])(cap : ∀ i,(v i).natDegree < h.natDegree)(z : (∑ i,h ^ i.val * v i) = 0) :
    ∀ i,v i = 0:=by
  intro i
  by_contra hi
  have d : (Finset.univ.filter (fun j=>v j ≠ 0)).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨j,hj,mx⟩:=Finset.exists_max_image _ (fun t=>t.val) d
  have c:v j ≠ 0:=(Finset.mem_filter.mp hj).2;have a:=natDegree_mul (pow_ne_zero j.val b) c;rw[natDegree_pow] at a;have e:=congrArg (fun q:F[X]=>q.coeff (h ^ j.val * v j).natDegree) z
  rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single j] at e
  . exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ b) c)) (by
      rwa[coeff_natDegree] at e)
  . intro k _ kj
    by_cases zk:v k = 0
    . rw[zk,mul_zero,coeff_zero]
    have le:=mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zk⟩);have lt:k.val + 1 <= j.val:=by have f:k.val ≠ j.val:=fun t=>kj (Fin.ext t);omega
    have t:=Nat.mul_le_mul_right h.natDegree lt;rw[add_mul,one_mul] at t;apply coeff_eq_zero_of_natDegree_lt;apply natDegree_mul_le.trans_lt;rw[natDegree_pow,a];have:=cap k;omega
  . simp
lemma Frame.u4e (f:Frame S P D h l p)(g:h.natDegree = D)(_hp : 0 < D)(c:ℕ)(a:max S.e.natDegree p.natDegree <= c) :
    Packed S 1 0 c (1:F[X]) /\ Packed S 1 0 c h:=by
  have b:Packed S 1 0 c (1:F[X]):=by
    refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩;intro R _ _ σ x y nil hJ hU he;rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
  have d:Packed S 1 0 c h:=by
    refine ⟨here S.e * C h - here p,?_,?_⟩
    . apply (natDegree_sub_le _ _).trans
      apply le_trans _ a;apply max_le_max _ (here_deg p);exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
    intro R _ _ σ x y nil hJ hU he;rw[f.ej,eval₂_add,eval₂_mul] at hJ;simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval];change S.e.eval₂ σ x * (h.eval₂ σ (x + y)) = _;rw[f.high R σ x y];linear_combination hJ
  exact ⟨b,d⟩
lemma Frame.uDGl (f:Frame S P D h l p)(b:h.natDegree = D)(m n k c r M:ℕ)(cc:max S.e.natDegree p.natDegree <= c)(dk:k < D)(du:m * D + k < S.U.natDegree)(ac : 0 < r)(ad:r <= P)(x:m * D + n * S.U.natDegree + k < (M + 1) * r)(s : (m * c + k + 1) * r < (m + 1) * (n + 1) * (k + 1)) : Cut S M:=by
  have hn:h ≠ 0:=by intro z;rw[z,natDegree_zero] at b;omega
  obtain ⟨e0,e1⟩:=f.u4e b (by omega) c cc
  obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _);have dv : (S.e ^ S.ℓ).natDegree <= S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
  let v:=S.e ^ S.ℓ
  let B (z:Fin (n + 1) × Fin (m + 1) × Fin (k + 1)) : F[X] :=
    h ^ z.2.1.val * Polynomial.X ^ z.2.2.val * S.U ^ z.1.val * v ^ (n - z.1.val)
  have pk (z) : Packed S m (n * S.ℓ) (m * c + k) (B z):=by
    have p1:Packed S m 0 (m * c) (h ^ z.2.1.val):=by
      have q:=(e0.pow (m - z.2.1.val)).mul (e1.pow z.2.1.val);have hz:z.2.1.val <= m:=by omega
      simp only[one_pow,one_mul,mul_one,mul_zero,zero_add] at q;rw[<- add_mul,Nat.sub_add_cancel hz] at q;exact q
    have p2:Packed S m 0 (m * c + k) (h ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by omega)
    have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n - z.1.val));simp only[mul_zero,add_zero,zero_add] at u;rw[<- add_mul,Nat.add_sub_of_le (show z.1.val <= n by omega)] at u
    exact u
  have top (z) : (B z).natDegree <= m * D + n * S.U.natDegree + k:=by
    apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;rw[add_assoc]
    have d1 : (h ^ z.2.1.val * Polynomial.X ^ z.2.2.val).natDegree <= m * D + k:=by
      apply natDegree_mul_le.trans;rw[natDegree_pow,b,natDegree_X_pow];exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (by omega)
    have d2 : (S.U ^ z.1.val).natDegree + (v ^ (n - z.1.val)).natDegree <= n * S.U.natDegree:=by
      rw[natDegree_pow,natDegree_pow];apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv));rw[<- add_mul,Nat.add_sub_of_le (show z.1.val <= n by omega)]
    omega
  have ab (w:Fin (n + 1) × Fin (m + 1) × Fin (k + 1) -> F) (ne:w ≠ 0) :
      (∑ z,C (w z) * B z) ≠ 0:=by
    let d (j:Fin (n + 1)) (i:Fin (m + 1)) : F[X]:=row (fun t=>w (j,i,t))
    let W (j:Fin (n + 1)) : F[X]:=∑ i:Fin (m + 1),h ^ i.val * d j i
    have dW (j) : (W j).natDegree < S.U.natDegree:=by
      apply lt_of_le_of_lt _ du;apply natDegree_sum_le_of_forall_le;intro i _;apply natDegree_mul_le.trans;rw[natDegree_pow,b];exact Nat.add_le_add (Nat.mul_le_mul_right D (by omega)) (row_deg _)
    have y (j) (hdv:S.U ∣ W j) : W j = 0:=by
      by_contra hnz
      exact (not_le_of_gt (dW j)) (natDegree_le_of_dvd hdv hnz)
    intro zero
    have rev : (∑ j:Fin (n + 1),W (Fin.rev j) * v ^ j.val * S.U ^ (n - j.val)) =
        ∑ j:Fin (n + 1),W j * S.U ^ j.val * v ^ (n - j.val):=by
      rw[<- Equiv.sum_comp (Fin.revPerm)];apply Finset.sum_congr rfl;intro j _;simp only[Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev,Nat.add_sub_add_right];have hj:j.val <= n:=by omega
      rw[Nat.sub_sub_self hj];ring
    have o : (∑ j:Fin (n + 1),W j * S.U ^ j.val * v ^ (n - j.val)) = 0:=by
      rw[<- zero,Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro j _;unfold W;rw[Finset.sum_mul,Finset.sum_mul,Fintype.sum_prod_type];apply Finset.sum_congr rfl;intro i _;unfold d row;rw[Finset.mul_sum,Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl;intro t _;unfold B;ring
    rw[<- rev] at o
    have aa:=uk4.layers f.un f.redU n (fun j=>W (Fin.rev j))
      (fun j=>y (Fin.rev j)) o
    have zW : ∀ j,W j = 0:=fun j=>by simpa [Fin.rev_rev] using aa (Fin.rev j)
    apply ne;funext ⟨j,i,t⟩;have zi:=uCdO hn (d j) (fun a=>(row_deg _).trans_lt (by rwa[b])) (zW j) i
    exact row_zero _ zi t
  have nc : (m * c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin (m + 1) × Fin (k + 1)):=by
    simp only[Fintype.card_prod,Fintype.card_fin];have:=s;nlinarith
  obtain ⟨g,gn,dg,w⟩:=interpolateWith S B m (n * S.ℓ) (m * c + k) r _ pk top ab
    (by rwa[f.len]) nc
  exact ⟨r,ac,g,gn,dg.trans_lt x,w⟩
end RectAndAxis61
namespace uADQ
variable {F:Type} [Field F]
def base61:List BF64 :=
  [elt 90132330843689587,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,
   elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,
   elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb]
def top61:List BF64 :=
  [elt 0x81f822acbd5db42c,elt 0xa94204003fb67fbf,elt 0x3c6495f85f3f2d1c,
   elt 0xb8c651b25127c18b,elt 0xec3674ece640f440,1]
lemma uAmN [CharP F 2](η:BF64 →+* F) :
    linear η high6 = linear η base61 + (linear η top61) ^ 256:=by
  have h:high6 = plus base61 (shift 8 top61):=by decide +kernel
  rw[show (256:ℕ) = 2 ^ 8 by decide,ujc,h]
  unfold linear;rw[lplus]
section BitHelpers
variable [CharP F 2]
private def LinSup (b a:ℕ)(f:F[X]) : Prop :=
  ∀ n:ℕ,f.coeff n ≠ 0 -> ∃ k:ℕ,b <= k /\ k <= a /\ n = 2 ^ k
private lemma factor {p q:F[X]} {m:ℕ}(h : (p * q).coeff m ≠ 0) :
    ∃ i j:ℕ,i + j = m /\ p.coeff i ≠ 0 /\ q.coeff j ≠ 0:=by
  rw[coeff_mul] at h;obtain ⟨⟨i,j⟩,mem,ne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h;exact ⟨i,j,Finset.mem_antidiagonal.mp mem,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
private lemma uA3H (η:BF64 →+* F)(xs:List BF64) :
    (linear η xs).coeff 0 = 0:=by
  have b : ∀ (ys:List BF64) (q:F[X]),q.coeff 0 = 0 ->
      (ucw.leval (C.comp η) ys q).coeff 0 = 0:=by
    intro ys
    induction ys with
    | nil=>intro q _;simp[ucw.leval]
    | cons a as iha =>
      intro q hq;rw[ucw.leval,coeff_add,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton];simp only[RingHom.comp_apply,coeff_C_zero,hq,mul_zero,zero_add];exact iha (q ^ 2) (by rw[_root_.sq,coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,hq,mul_zero])
  exact b xs Polynomial.X (by simp)
private lemma u7f (η:BF64 →+* F)(xs:List BF64)(a:ℕ)(e:xs.length <= a + 1) :
    LinSup 0 a (linear η xs):=by
  intro n hn;have b:n <= 2 ^ a:=(le_natDegree_of_ne_zero hn).trans (ujC η xs a e)
  have c : 0 < n:=by
    by_contra! h0
    have f:n = 0:=by omega
    subst f;exact hn (uA3H η xs)
  obtain ⟨k,hk⟩:=ueW η xs n c hn;have d:k <= a:=(Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hk ▸ b)
  exact ⟨k,Nat.zero_le k,d,hk⟩
private lemma linSup_sq {b a:ℕ} {f:F[X]}(c:LinSup b a f) :
    LinSup (b + 1) (a + 1) (f ^ 2):=by intro n hn;obtain ⟨j,hj,hc⟩:=uiL f 1 n (by simpa using hn);obtain ⟨k,hlo,hhi,rfl⟩:=c j hc;refine ⟨k + 1,by omega,by omega,?_⟩;rw[pow_succ',Nat.mul_comm];simpa using hj
private lemma uAhz {b a:ℕ} {f:F[X]}(c:LinSup b a f) :
    LinSup (b + 2) (a + 2) (f ^ 4):=by
  have h:=linSup_sq (linSup_sq c);rwa[<- pow_mul] at h
private lemma uC8a (u:F[X])(q:ℕ) :
    (u ^ 256).coeff (256 * q) = u.coeff q ^ 256:=by
  have c:u = ∑ n ∈ u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
  conv_lhs=>rw[c]
  rw[show (256:ℕ) = 2 ^ 8 by decide,sum_pow_char_pow,finsetSum_coeff]
  by_cases a:q ∈ u.support
  . rw[Finset.sum_eq_single q]
    . simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm q (2 ^ 8))]
    . intro b _ hbq
      simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b * 2 ^ 8 ≠ 2 ^ 8 * q by omega)]
    . intro h;exact absurd a h
  . rw[Finset.sum_eq_zero]
    . have d:u.coeff q = 0:=notMem_support_iff.mp a
      rw[d,zero_pow (by decide : (2:ℕ) ^ 8 ≠ 0)]
    . intro b hb
      have hbq:b ≠ q:=fun h=>a (h ▸ hb)
      simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b * 2 ^ 8 ≠ 2 ^ 8 * q by omega)]
private lemma uC8b {u v:F[X]} {n:ℕ}(b : (u ^ 256 * v).coeff n ≠ 0) :
    ∃ k j:ℕ,256 * k + j = n /\ u.coeff k ≠ 0 /\ v.coeff j ≠ 0:=by obtain ⟨a,j,e,ha,hj⟩:=factor b;obtain ⟨k,hk,huk⟩:=uiL u 8 a (by simpa using ha);exact ⟨k,j,by norm_num at hk;omega,huk,hj⟩
private lemma uwf {u v P:F[X]} {q r s D:ℕ}(j:v.natDegree <= D)(x:s <= D)(l:r + s < 256)(i : ∀ e d:ℕ,d <= D -> P.coeff e ≠ 0 -> (e + d) % 256 = r + s -> e = r /\ d = s) :
    (u ^ 256 * v * P).coeff (256 * q + (r + s)) = u.coeff q ^ 256 * v.coeff s * P.coeff r:=by
  rw[mul_assoc,coeff_mul];rw[Finset.sum_eq_single (256 * q,r + s)]
  . rw[uC8a,coeff_mul,Finset.sum_eq_single (s,r)]
    . ring
    . rintro ⟨d,e⟩ mem ne
      have g:d + e = r + s:=Finset.mem_antidiagonal.mp mem
      by_cases f:v.coeff d = 0
      . rw[f,zero_mul]
      by_cases c:P.coeff e = 0
      . rw[c,mul_zero]
      have y:d <= D:=(le_natDegree_of_ne_zero f).trans j;obtain ⟨rfl,rfl⟩:=i e d y c (by rw[add_comm,g,Nat.mod_eq_of_lt l])
      exact absurd rfl ne
    . intro h;exact absurd (Finset.mem_antidiagonal.mpr (add_comm s r)) h
  . rintro ⟨a,b⟩ mem ne
    have w:a + b = 256 * q + (r + s):=Finset.mem_antidiagonal.mp mem
    by_cases ha : (u ^ 256).coeff a = 0
    . rw[ha,zero_mul]
    by_cases k : (v * P).coeff b = 0
    . rw[k,mul_zero]
    obtain ⟨m,hm,_⟩:=uiL u 8 a (by simpa using ha)
    obtain ⟨d,e,g,f,c⟩:=factor k;have y:d <= D:=(le_natDegree_of_ne_zero f).trans j
    have n : (e + d) % 256 = r + s:=by
      have t:a = 256 * m:=by norm_num at hm;omega
      have:b % 256 = (r + s) % 256:=by omega
      rw[Nat.mod_eq_of_lt l] at this;rwa[add_comm,g]
    obtain ⟨her,hds⟩:=i e d y c n;have p:b = r + s:=by omega
    have o:a = 256 * q:=by omega
    exact absurd (Prod.ext o p) ne
  . intro h;exact absurd (Finset.mem_antidiagonal.mpr (rfl : 256 * q + (r + s) = 256 * q + (r + s))) h
private lemma uAD9 {u v P:F[X]} {q r s D:ℕ}(f:v.natDegree <= D)(g:r + s < 256)(c : ∀ e d:ℕ,d <= D -> P.coeff e ≠ 0 -> (e + d) % 256 ≠ r + s) :
    (u ^ 256 * v * P).coeff (256 * q + (r + s)) = 0:=by
  rw[mul_assoc]
  by_contra hnz
  obtain ⟨k,b,e,_,hb⟩:=uC8b hnz;obtain ⟨d,ep,hde,hvd,hpe⟩:=factor hb;have hd:d <= D:=(le_natDegree_of_ne_zero hvd).trans f
  have a : (ep + d) % 256 = r + s:=by
    have:b % 256 = (r + s) % 256:=by omega
    rw[Nat.mod_eq_of_lt g] at this;rwa[add_comm,hde]
  exact c ep d hd hpe a
private lemma uxx {u v:F[X]} {q r s D:ℕ}(a:v.natDegree <= D)(b:r + s < 256)(c:D < r + s) :
    (u ^ 256 * v).coeff (256 * q + (r + s)) = 0:=by
  have h:=uAD9 (u:=u) (v:=v) (P:=1) (q:=q) (r:=r) (s:=s)
    (D:=D) a b (by
      intro e d hd h1
      have f:e = 0:=by
        by_contra hne
        exact h1 (by simp[coeff_one,hne])
      subst f;omega)
  simpa using h
private def cAt (xs:List BF64)(sh:ℕ)(k:ℕ) : BF64 :=
  if k < sh then 0 else (atIndex xs (k - sh)) ^ (2 ^ sh)
private lemma uyz (η:BF64 →+* F)(xs:List BF64)(sh k:ℕ) :
    ((linear η xs) ^ (2 ^ sh)).coeff (2 ^ k) = η (cAt xs sh k):=by
  let p:=linear η xs;have g:p = ∑ n ∈ p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm;change (p ^ (2 ^ sh)).coeff (2 ^ k) = _
  conv_lhs=>rw[g]
  rw[sum_pow_char_pow,finsetSum_coeff];unfold cAt
  by_cases h:k < sh
  . rw[if_pos h,map_zero]
    apply Finset.sum_eq_zero;intro n hn
    have f : 0 < n:=by
      by_contra! h0
      have a:n = 0:=by omega
      subst a;exact (mem_support_iff.mp hn) (uA3H η xs)
    have l : 2 ^ k < 2 ^ sh:=Nat.pow_lt_pow_right (by decide : 1 < 2) h
    have j : 2 ^ sh <= n * 2 ^ sh:=Nat.le_mul_of_pos_left _ f;simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show n * 2 ^ sh ≠ 2 ^ k by omega)]
  . rw[if_neg h,map_pow]
    have d : 2 ^ (k - sh) * 2 ^ sh = 2 ^ k:=by rw[<- pow_add,Nat.sub_add_cancel (by omega)]
    by_cases c : 2 ^ (k - sh) ∈ p.support
    . rw[Finset.sum_eq_single (2 ^ (k - sh))]
      . simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos d,p,uek]
      . intro b _ hb
        have e:b * 2 ^ sh ≠ 2 ^ k:=fun heq =>
          hb (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ sh) (heq.trans d.symm))
        simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg e]
      . intro i;exact absurd c i
    . rw[Finset.sum_eq_zero]
      . have a:p.coeff (2 ^ (k - sh)) = 0:=notMem_support_iff.mp c
        simp only[p,uek] at a;rw[a,zero_pow (by positivity)]
      . intro b hb
        have e:b * 2 ^ sh ≠ 2 ^ k:=fun heq =>
          c ((Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ sh) (heq.trans d.symm)) ▸ hb)
        simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg e]
private lemma uDAB {p q r:F[X]} {aq o ar al au am:ℕ}(t:LinSup aq o p)(hq:LinSup ar al q)(hr:LinSup au am r)
    {a b c:ℕ}(d:a < b)(f:b < c) :
    (p * q * r).coeff (2 ^ a + 2 ^ b + 2 ^ c) =
      (p.coeff (2 ^ a) * q.coeff (2 ^ b) + p.coeff (2 ^ b) * q.coeff (2 ^ a)) * r.coeff (2 ^ c) +
      (p.coeff (2 ^ a) * q.coeff (2 ^ c) + p.coeff (2 ^ c) * q.coeff (2 ^ a)) * r.coeff (2 ^ b) +
      (p.coeff (2 ^ b) * q.coeff (2 ^ c) + p.coeff (2 ^ c) * q.coeff (2 ^ b)) * r.coeff (2 ^ a):=by
  have e : ∀ x y u v:ℕ,x < y -> 2 ^ u + 2 ^ v = 2 ^ x + 2 ^ y ->
      (u = x /\ v = y) \/ (u = y /\ v = x):=by
    intro x y u v hxy huv
    have g:max u v = y:=by
      have ak:y <= max u v:=by
        by_contra! hlt
        have hu : 2 ^ u <= 2 ^ (y - 1):=Nat.pow_le_pow_right (by decide) (by omega)
        have hv : 2 ^ v <= 2 ^ (y - 1):=Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ y = 2 * 2 ^ (y - 1):=by
          conv_lhs=>rw[<- Nat.sub_add_cancel (by omega : 1 <= y),pow_succ']
        have : 0 < 2 ^ x:=by positivity
        omega
      have s:max u v <= y:=by
        by_contra! hgt
        have ae : 2 ^ (y + 1) <= 2 ^ max u v:=Nat.pow_le_pow_right (by decide) (by omega)
        have av : 2 ^ max u v <= 2 ^ u + 2 ^ v:=by
          rcases le_total u v with h | h <;> simp[max_eq_left,max_eq_right,h]
        have aE : 2 ^ x < 2 ^ y:=Nat.pow_lt_pow_right (by decide) hxy
        have : 2 ^ (y + 1) = 2 * 2 ^ y:=by rw[pow_succ']
        omega
      omega
    rcases le_total u v with h | h
    . rw[max_eq_right h] at g;subst g
      have ai : 2 ^ u = 2 ^ x:=by omega
      exact .inl ⟨Nat.pow_right_injective (by decide : 1 < 2) ai,rfl⟩
    . rw[max_eq_left h] at g;subst g
      have aj : 2 ^ v = 2 ^ x:=by omega
      exact .inr ⟨rfl,Nat.pow_right_injective (by decide : 1 < 2) aj⟩
  have aa : ∀ i j k:ℕ,2 ^ i + 2 ^ j + 2 ^ k = 2 ^ a + 2 ^ b + 2 ^ c ->
      (i = a /\ j = b /\ k = c) \/ (i = b /\ j = a /\ k = c) \/
      (i = a /\ j = c /\ k = b) \/ (i = c /\ j = a /\ k = b) \/
      (i = b /\ j = c /\ k = a) \/ (i = c /\ j = b /\ k = a):=by
    intro i j k heq
    have ax:max i (max j k) = c:=by
      have aG (x:ℕ) (hx:x < c) : 2 ^ x <= 2 ^ (c - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have ak:c <= max i (max j k):=by
        by_contra! hlt
        have o:i <= c - 1:=by omega
        have an:j <= c - 1:=by omega
        have ao:k <= c - 1:=by omega
        have hc : 2 ^ c = 2 * 2 ^ (c - 1):=by
          conv_lhs=>rw[<- Nat.sub_add_cancel (by omega : 1 <= c),pow_succ']
        have af : 2 ^ (c - 1) = 2 * 2 ^ (c - 2):=by
          conv_lhs=>rw[show c - 1 = (c - 2) + 1 by omega,pow_succ']
        have l : ∀ x:ℕ,2 ^ x ≠ 2 ^ a + 2 ^ b:=by
          intro x hx;have ay : 2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by decide) d
          have aF:b < x:=by
            by_contra! s
            have : 2 ^ x <= 2 ^ b:=Nat.pow_le_pow_right (by decide) s
            have : 0 < 2 ^ a:=by positivity
            omega
          have : 2 ^ (b + 1) <= 2 ^ x:=Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ (b + 1) = 2 * 2 ^ b:=by rw[pow_succ']
          omega
        by_cases h1:i = c - 1 /\ j = c - 1
        . rw[h1.1,h1.2] at heq;exact l k (by omega)
        by_cases h2:i = c - 1 /\ k = c - 1
        . rw[h2.1,h2.2] at heq;exact l j (by omega)
        by_cases h3:j = c - 1 /\ k = c - 1
        . rw[h3.1,h3.2] at heq;exact l i (by omega)
        have ad : 2 ^ i + 2 ^ j + 2 ^ k <= 2 ^ c:=by
          have n (u v w:ℕ) (hu:u <= c - 1) (hv:v <= c - 2) (hw:w <= c - 2) :
              2 ^ u + 2 ^ v + 2 ^ w <= 2 ^ c:=by
            have:=Nat.pow_le_pow_right (by decide : 1 <= 2) hu
            have:=Nat.pow_le_pow_right (by decide : 1 <= 2) hv
            have:=Nat.pow_le_pow_right (by decide : 1 <= 2) hw
            linarith only[hc,af,‹2 ^ u <= 2 ^ (c - 1)›,‹2 ^ v <= 2 ^ (c - 2)›,‹2 ^ w <= 2 ^ (c - 2)›]
          by_cases aC:i = c - 1
          . exact n i j k o (by omega) (by omega)
          by_cases aD:j = c - 1
          . have:=n j i k an (by omega) (by omega);omega
          . have:=n k i j ao (by omega) (by omega);omega
        have ab : 0 < 2 ^ a:=by positivity
        have ac : 0 < 2 ^ b:=by positivity
        linarith only[heq,ad,ab,ac]
      have s:max i (max j k) <= c:=by
        by_contra! hgt
        have ae : 2 ^ (c + 1) <= 2 ^ max i (max j k) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have aw : 2 ^ max i (max j k) <= 2 ^ i + 2 ^ j + 2 ^ k:=by
          rcases le_total i (max j k) with h1 | h1
          . rw[max_eq_right h1]
            rcases le_total j k with h2 | h2
            . rw[max_eq_right h2];exact Nat.le_add_left _ _
            . rw[max_eq_left h2];exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
          . rw[max_eq_left h1];exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        have az : 2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by decide) d
        have aB : 2 ^ (c + 1) = 2 * 2 ^ c:=by rw[pow_succ']
        have aA : 2 ^ a + 2 ^ b < 2 ^ c:=by
          have : 2 ^ b <= 2 ^ (c - 1):=Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ c = 2 * 2 ^ (c - 1):=by
            conv_lhs=>rw[<- Nat.sub_add_cancel (by omega : 1 <= c),pow_succ']
          omega
        omega
      omega
    by_cases hk:k = c
    . subst hk
      rcases e a b i j d (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    by_cases hj:j = c
    . subst hj
      rcases e a b i k d (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have hi:i = c:=by omega
    subst hi;rcases e a b j k d (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  let S:Finset (ℕ × ℕ):={(2 ^ a + 2 ^ b,2 ^ c),(2 ^ a + 2 ^ c,2 ^ b),(2 ^ b + 2 ^ c,2 ^ a)}
  have sub:S ⊆ Finset.antidiagonal (2 ^ a + 2 ^ b + 2 ^ c):=by
    intro z hz;simp only[S,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl | rfl <;> apply Finset.mem_antidiagonal.mpr <;> dsimp only <;> omega
  have m (x y:ℕ) (hxy:x < y) :
      (p * q).coeff (2 ^ x + 2 ^ y) = p.coeff (2 ^ x) * q.coeff (2 ^ y) + p.coeff (2 ^ y) * q.coeff (2 ^ x):=by
    let T:Finset (ℕ × ℕ):={(2 ^ x,2 ^ y),(2 ^ y,2 ^ x)}
    have ah:T ⊆ Finset.antidiagonal (2 ^ x + 2 ^ y):=by
      intro z hz;simp only[T,Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl <;> apply Finset.mem_antidiagonal.mpr <;> dsimp only <;> omega
    rw[coeff_mul,<- Finset.sum_subset ah]
    . have ap : (2:ℕ) ^ x ≠ 2 ^ y:=(Nat.pow_lt_pow_right (by decide) hxy).ne
      simp[T,ap]
    . rintro ⟨u,v⟩ mem out
      have huv:u + v = 2 ^ x + 2 ^ y:=Finset.mem_antidiagonal.mp mem;simp only[T,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
      by_contra nz
      obtain ⟨i,_,_,rfl⟩:=t u (left_ne_zero_of_mul nz);obtain ⟨j,_,_,rfl⟩:=hq v (right_ne_zero_of_mul nz);rcases e x y i j hxy huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      . exact out (.inl ⟨rfl,rfl⟩)
      . exact out (.inr ⟨rfl,rfl⟩)
  rw[coeff_mul,<- Finset.sum_subset sub]
  . have h12 : (2:ℕ) ^ a + 2 ^ b ≠ 2 ^ a + 2 ^ c:=by
      have:=Nat.pow_lt_pow_right (by decide : 1 < 2) f;omega
    have h13 : (2:ℕ) ^ a + 2 ^ b ≠ 2 ^ b + 2 ^ c:=by
      have:=Nat.pow_lt_pow_right (by decide : 1 < 2) (d.trans f);omega
    have h23 : (2:ℕ) ^ a + 2 ^ c ≠ 2 ^ b + 2 ^ c:=by
      have:=Nat.pow_lt_pow_right (by decide : 1 < 2) d;omega
    simp only[S,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
      h12,h13,h23,false_and,or_self,not_false_eq_true,Finset.sum_singleton]
    rw[m a b d,m a c (d.trans f),m b c f];ring
  . rintro ⟨u,v⟩ mem out
    have huv:u + v = 2 ^ a + 2 ^ b + 2 ^ c:=Finset.mem_antidiagonal.mp mem;simp only[S,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at out
    by_contra nz
    obtain ⟨x,y,hxy,hx,hy⟩:=factor (left_ne_zero_of_mul nz);obtain ⟨i,_,_,rfl⟩:=t x hx;obtain ⟨j,_,_,rfl⟩:=hq y hy;obtain ⟨k,_,_,rfl⟩:=hr v (right_ne_zero_of_mul nz);have ag : 2 ^ i + 2 ^ j + 2 ^ k = 2 ^ a + 2 ^ b + 2 ^ c:=by omega
    rcases aa i j k ag with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    . exact out (.inl ⟨by omega,rfl⟩)
    . exact out (.inl ⟨by omega,rfl⟩)
    . exact out (.inr (.inl ⟨by omega,rfl⟩))
    . exact out (.inr (.inl ⟨by omega,rfl⟩))
    . exact out (.inr (.inr ⟨by omega,rfl⟩))
    . exact out (.inr (.inr ⟨by omega,rfl⟩))
private def m3 (f:List BF64)(d:ℕ)(g:List BF64)(e:ℕ)(i:List BF64)(h:ℕ)(a b c:ℕ) : BF64 :=
  (cAt f d a * cAt g e b + cAt f d b * cAt g e a) * cAt i h c +
  (cAt f d a * cAt g e c + cAt f d c * cAt g e a) * cAt i h b +
  (cAt f d b * cAt g e c + cAt f d c * cAt g e b) * cAt i h a
private lemma uABe (η:BF64 →+* F)(g:List BF64)(d k:ℕ)(q:g.length <= k + 1)(h:List BF64)(e l:ℕ)(r:h.length <= l + 1)(i:List BF64)(f m:ℕ)(s:i.length <= m + 1)(n:d <= 2)(o:e <= 2)(p:f <= 2)
    {a b c:ℕ}(t:a < b)(v:b < c) :
    ((linear η g) ^ (2 ^ d) * (linear η h) ^ (2 ^ e) * (linear η i) ^ (2 ^ f)).coeff
      (2 ^ a + 2 ^ b + 2 ^ c) = η (m3 g d h e i f a b c):=by
  have j (xs:List BF64) (sh hi:ℕ) (hl:xs.length <= hi + 1) (hsh:sh <= 2) :
      LinSup sh (hi + sh) ((linear η xs) ^ (2 ^ sh)):=by
    have base:=u7f η xs hi hl
    interval_cases sh
    . simpa using base
    . simpa using linSup_sq base
    . simpa using uAhz base
  rw[uDAB (j g d k q n) (j h e l r o)
    (j i f m s p) t v]
  simp only[uyz,m3,map_add,map_mul]
private def row5 (a b c:ℕ) : List BF64 :=
  [m3 low6 0 base61 1 top61 2 a b c,
   m3 low6 0 base61 1 top61 1 a b c,
   m3 low6 0 base61 0 top61 2 a b c,
   m3 low6 0 base61 0 top61 1 a b c,
   m3 low6 0 top61 0 top61 1 a b c]
private def mat5:List (List BF64) :=
  [row5 5 6 7,row5 4 6 7,row5 4 5 7,row5 3 6 7,row5 3 5 7]
private def uA0F:List BF64 :=
  [elt 0x266596656f0f99a8,elt 0x455645ac06f24623,elt 0x14c95e87bb30f239,elt 0x8db41abd0611e698,elt 0x2b77eccbfbbcd814]
private def uA0G:List BF64 :=
  [elt 0x511d70efe2aed04b,elt 0x24a0b425c5f61882,elt 0x39281cb4d37b5972,elt 0xb242df15912b6aa9,elt 0xd9cc1c0b4f84befd]
private def uA0H:List BF64 :=
  [elt 0x4325bf4d73dedf76,elt 0x1a657a76c30f0cc6,elt 0x4a37e61b925e7e17,elt 0x74ff8b705282e168,elt 0x30b1d67eaa323dbf]
private def uACe (v:List BF64) : List BF64 :=
  List.ofFn (fun j:Fin 5 =>
    ∑ i:Fin 5,atIndex v i.val * atIndex (mat5.getD i.val []) j.val)
private lemma uBYq:uACe uA0F = [1,0,0,0,0]:=by decide +kernel
private lemma uBYr:uACe uA0G = [0,0,0,1,0]:=by decide +kernel
private lemma uBYs:uACe uA0H = [0,0,0,0,1]:=by decide +kernel
private lemma solve5 (η:BF64 →+* F)(x0 x1 x2 x3 x4:F)(h : ∀ i:Fin 5,
      x0 * η (atIndex (mat5.getD i.val []) 0) +
      x1 * η (atIndex (mat5.getD i.val []) 1) +
      x2 * η (atIndex (mat5.getD i.val []) 2) +
      x3 * η (atIndex (mat5.getD i.val []) 3) +
      x4 * η (atIndex (mat5.getD i.val []) 4) = 0) :
    x0 = 0 /\ x3 = 0 /\ x4 = 0:=by
  have b (v:List BF64) (b0 b1 b2 b3 b4:BF64)
      (hc:uACe v = [b0,b1,b2,b3,b4]) :
      x0 * η b0 + x1 * η b1 + x2 * η b2 + x3 * η b3 + x4 * η b4 = 0:=by
    have k : ∑ i:Fin 5,η (atIndex v i.val) *
        (x0 * η (atIndex (mat5.getD i.val []) 0) +
         x1 * η (atIndex (mat5.getD i.val []) 1) +
         x2 * η (atIndex (mat5.getD i.val []) 2) +
         x3 * η (atIndex (mat5.getD i.val []) 3) +
         x4 * η (atIndex (mat5.getD i.val []) 4)) = 0:=by
      apply Finset.sum_eq_zero;intro i _;rw[h i,mul_zero]
    have a (j:Fin 5) (bj:BF64) (hj : (uACe v).getD j.val 0 = bj) :
        ∑ i:Fin 5,η (atIndex v i.val) * η (atIndex (mat5.getD i.val []) j.val) = η bj:=by
      rw[<- hj];unfold uACe
      simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,
        Option.getD_some,map_sum,map_mul]
    have c:=a 0 b0 (by rw[hc];rfl)
    have d:=a 1 b1 (by rw[hc];rfl)
    have e:=a 2 b2 (by rw[hc];rfl)
    have f:=a 3 b3 (by rw[hc];rfl)
    have g:=a 4 b4 (by rw[hc];rfl)
    rw[<- c,<- d,<- e,<- f,<- g]
    rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      <- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
    refine Eq.trans ?_ k;apply Finset.sum_congr rfl;intro i _
    change x0 * (η (atIndex v i.val) * η (atIndex (mat5.getD i.val []) 0)) +
      x1 * (η (atIndex v i.val) * η (atIndex (mat5.getD i.val []) 1)) +
      x2 * (η (atIndex v i.val) * η (atIndex (mat5.getD i.val []) 2)) +
      x3 * (η (atIndex v i.val) * η (atIndex (mat5.getD i.val []) 3)) +
      x4 * (η (atIndex v i.val) * η (atIndex (mat5.getD i.val []) 4)) = _
    ring
  refine ⟨?_,?_,?_⟩
  . have:=b uA0F 1 0 0 0 0 uBYq;simpa using this
  . have:=b uA0G 0 0 0 1 0 uBYr;simpa using this
  . have:=b uA0H 0 0 0 0 1 uBYs;simpa using this
private def rs5:Fin 5 -> ℕ
  | 0=>224 | 1=>208 | 2=>176 | 3=>200 | 4=>168
private lemma uAic :
    ∀ i:Fin 9,2 ^ i.val = 256 \/ 2 ^ i.val = 128 \/ 2 ^ i.val = 64 \/ (1 <= 2 ^ i.val /\ 2 ^ i.val <= 32):=by decide
private lemma uA9N :
    ∀ i:Fin 9,2 ^ i.val = 256 \/ (1 <= 2 ^ i.val /\ 2 ^ i.val <= 4) \/ (8 <= 2 ^ i.val /\ 2 ^ i.val <= 128 /\ 8 ∣ 2 ^ i.val):=by decide
private lemma uAGY :
    ∀ r:Fin 5,168 <= rs5 r /\ rs5 r <= 224 /\ (rs5 r <= 176 \/ 200 <= rs5 r) /\ 8 ∣ rs5 r:=by decide
private lemma uA9M (i j:Fin 9)(a:Fin 5) :
    let n:=(2 ^ i.val + 2 ^ j.val) % 256
    n + 6 < rs5 a \/ rs5 a + 5 < n:=by
  have b:=uAic i;have c:=uAic j;obtain ⟨lo,up,cut,_⟩:=uAGY a;dsimp only;omega
private lemma uAid (i j k:Fin 9)(a:Fin 5)(d:rs5 a <= (2 ^ i.val + 2 ^ j.val + 2 ^ k.val) % 256)(up : (2 ^ i.val + 2 ^ j.val + 2 ^ k.val) % 256 <= rs5 a + 5) :
    8 <= 2 ^ i.val /\ 2 ^ i.val <= 128 /\ 8 ∣ 2 ^ i.val:=by have b:=uA9M j k a;dsimp only at b;have c:=(uAGY a).1;rcases uA9N i with e|e|e;{omega};{omega};{exact e}
private lemma uCZA (i:Fin 8)(j:Fin 9)(k:Fin 8)(c:Fin 5) :
    let n:ℕ:=2 ^ i.val + 2 ^ j.val + 2 ^ k.val
    rs5 c <= n % 256 -> n % 256 <= rs5 c + 5 -> n = rs5 c:=by dsimp only;intro d up;let a:Fin 9:=⟨i.val,by omega⟩;let b:Fin 9:=⟨k.val,by omega⟩;have h1:=uAid a j b c d up;have h2:=uAid j a b c (by dsimp[a,b];omega) (by dsimp[a,b];omega);have h3:=uAid b j a c (by dsimp[a,b];omega) (by dsimp[a,b];omega);dsimp[a,b] at h1 h2 h3;have e:=uAGY c;omega
private lemma uA9L (a:Fin 5)(s:Fin 6)(i:Fin 8)(j:Fin 9)(k:Fin 8)(d:ℕ)(c:d <= s.val)(e : (2 ^ i.val + 2 ^ j.val + 2 ^ k.val + d) % 256 = rs5 a + s.val) :
    2 ^ i.val + 2 ^ j.val + 2 ^ k.val = rs5 a /\ d = s.val:=by have b:=uCZA i j k a;dsimp only at b;have h:=b (by omega) (by omega);exact ⟨h,by omega⟩
private lemma uBc5 :
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 9,∀ d:Fin 9,
      (2 ^ i.val + d.val) % 256 ≠ rs5 ri + s.val:=by
  intro ri s i d he;have a:=uAic i;have b:=(uAGY ri).1;omega
private lemma uBc6 :
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 9,∀ j:Fin 9,∀ d:Fin 7,
      (2 ^ i.val + 2 ^ j.val + d.val) % 256 ≠ rs5 ri + s.val:=by
  intro ri s i j d he;have h:=uA9M i j ri;have a:=(uAGY ri).1;dsimp only at h;omega
private lemma uAad :
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 8,∀ j:Fin 9,∀ k:Fin 8,∀ d:Fin 5,
      d.val <= 2 * (s.val / 2) ->
      (2 ^ i.val + 2 ^ j.val + 2 ^ k.val + d.val) % 256 = rs5 ri + s.val ->
      2 ^ i.val + 2 ^ j.val + 2 ^ k.val = rs5 ri /\ d.val = s.val:=by
  intro ri s i j k d hd he;exact uA9L ri s i j k d.val (by omega) he
private lemma uBc4 :
    ∀ ri:Fin 5,∀ s:Fin 6,∀ i:Fin 8,∀ j:Fin 6,∀ k:Fin 7,∀ d:Fin 6,
      d.val <= s.val ->
      (2 ^ i.val + 2 ^ j.val + 2 ^ k.val + d.val) % 256 = rs5 ri + s.val ->
      2 ^ i.val + 2 ^ j.val + 2 ^ k.val = rs5 ri /\ d.val = s.val:=by
  intro ri s i j k d hd he;exact uA9L ri s i ⟨j.val,by omega⟩ ⟨k.val,by omega⟩ d.val hd he
private def row6 (k:ℕ) : List BF64 :=
  [cAt top61 2 k,cAt base61 1 k,cAt base61 0 k,cAt low6 0 k,cAt top61 1 k,cAt top61 0 k]
private def mat56:List (List BF64) :=
  [row6 7,row6 6,row6 5,row6 4,row6 3]
private def invA5:List (List BF64) :=
  [[elt 0x9faa07cd627c8c00,elt 0xf057793ce95d6bdd,elt 0x6e9668fa9e1dcf00,elt 0x6982bc0de2f58cd3,elt 0xcfc1ce6420e02158],
   [elt 0xa1d0efb1daab1815,elt 0x2ba8a32d31d72792,elt 0xe966c46ecb5687e3,elt 0x91068fb16d7241f0,elt 0x78fd9fb319005c17],
   [elt 0xdedbfa1f01f4909d,elt 0xb8c845a402e5b63b,elt 0xacfbb525eb6755a3,elt 0x8cd1aafe68402a51,elt 0x61d366a37c6af237],
   [elt 0x80c05cff2eb4c2b4,elt 0x150064da3e90cf8d,elt 0x88bfaa591dea7e6f,elt 0x8137dc4191966fd8,elt 0xef973e8f5206066a],
   [elt 0xedbef76652116d9b,elt 0x78c395f3e05256d,elt 0xef785853979de97f,elt 0xb2dc66eae6f61d4f,elt 0x8c36ca1c67c4f4f4]]
private def vNull:List BF64 :=
  [elt 0xed5f8a49229fd8e9,elt 0xdb2abcdea453a25,elt 0xf0ff17ebb1d9ad4f,
   elt 0x1dcfbc65d032c076,elt 0x3a387d9d9d4c4a3b]
private def u5w (v:List BF64) : List BF64 :=
  List.ofFn (fun j:Fin 6 =>
    ∑ i:Fin 5,atIndex v i.val * atIndex (mat56.getD i.val []) j.val)
private lemma uBYl:u5w (invA5.getD 0 []) = [1,0,0,0,0,atIndex vNull 0]:=by decide +kernel
private lemma uBYm:u5w (invA5.getD 1 []) = [0,1,0,0,0,atIndex vNull 1]:=by decide +kernel
private lemma uBYn:u5w (invA5.getD 2 []) = [0,0,1,0,0,atIndex vNull 2]:=by decide +kernel
private lemma uBYo:u5w (invA5.getD 3 []) = [0,0,0,1,0,atIndex vNull 3]:=by decide +kernel
private lemma uBYp:u5w (invA5.getD 4 []) = [0,0,0,0,1,atIndex vNull 4]:=by decide +kernel
private lemma uBYt :
    atIndex vNull 1 * atIndex vNull 4 ^ 2 * atIndex vNull 2 ^ 4 +
    atIndex vNull 1 ^ 3 * 1 ^ 4 +
    atIndex vNull 0 * atIndex vNull 2 ^ 6 ≠ 0:=by decide +kernel
private lemma uBYk :
    cAt base61 0 7 * cAt low6 0 6 + cAt base61 0 6 * cAt low6 0 7 ≠ 0:=by decide +kernel
private lemma uBN1 (η:BF64 →+* F)(d b c g e a:F)(h : ∀ i:Fin 5,
      d * η (atIndex (mat56.getD i.val []) 0) +
      b * η (atIndex (mat56.getD i.val []) 1) +
      c * η (atIndex (mat56.getD i.val []) 2) +
      g * η (atIndex (mat56.getD i.val []) 3) +
      e * η (atIndex (mat56.getD i.val []) 4) +
      a * η (atIndex (mat56.getD i.val []) 5) = 0)(l:b * e ^ 2 * c ^ 4 + b ^ 3 * a ^ 4 + d * c ^ 6 = 0) :
    d = 0 /\ b = 0 /\ c = 0 /\ g = 0 /\ e = 0 /\ a = 0:=by
  have k (v:List BF64) (b0 b1 b2 b3 b4 b5:BF64)
      (hc:u5w v = [b0,b1,b2,b3,b4,b5]) :
      d * η b0 + b * η b1 + c * η b2 + g * η b3 + e * η b4 + a * η b5 = 0:=by
    have aa : ∑ i:Fin 5,η (atIndex v i.val) *
        (d * η (atIndex (mat56.getD i.val []) 0) +
         b * η (atIndex (mat56.getD i.val []) 1) +
         c * η (atIndex (mat56.getD i.val []) 2) +
         g * η (atIndex (mat56.getD i.val []) 3) +
         e * η (atIndex (mat56.getD i.val []) 4) +
         a * η (atIndex (mat56.getD i.val []) 5)) = 0:=by
      apply Finset.sum_eq_zero;intro i _;rw[h i,mul_zero]
    have f (j:Fin 6) (bj:BF64) (hj : (u5w v).getD j.val 0 = bj) :
        ∑ i:Fin 5,η (atIndex v i.val) * η (atIndex (mat56.getD i.val []) j.val) = η bj:=by
      rw[<- hj];unfold u5w
      simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,j.isLt,↓reduceDIte,
        Option.getD_some,map_sum,map_mul]
    have t:=f 0 b0 (by rw[hc];rfl)
    have w:=f 1 b1 (by rw[hc];rfl)
    have x:=f 2 b2 (by rw[hc];rfl)
    have y:=f 3 b3 (by rw[hc];rfl)
    have z:=f 4 b4 (by rw[hc];rfl)
    have c5:=f 5 b5 (by rw[hc];rfl)
    rw[<- t,<- w,<- x,<- y,<- z,<- c5]
    rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      <- Finset.sum_add_distrib,<- Finset.sum_add_distrib,<- Finset.sum_add_distrib,
      <- Finset.sum_add_distrib,<- Finset.sum_add_distrib]
    refine Eq.trans ?_ aa;apply Finset.sum_congr rfl;intro i _
    change d * (η (atIndex v i.val) * η (atIndex (mat56.getD i.val []) 0)) +
      b * (η (atIndex v i.val) * η (atIndex (mat56.getD i.val []) 1)) +
      c * (η (atIndex v i.val) * η (atIndex (mat56.getD i.val []) 2)) +
      g * (η (atIndex v i.val) * η (atIndex (mat56.getD i.val []) 3)) +
      e * (η (atIndex v i.val) * η (atIndex (mat56.getD i.val []) 4)) +
      a * (η (atIndex v i.val) * η (atIndex (mat56.getD i.val []) 5)) = _
    ring
  have m:d = η (atIndex vNull 0) * a:=by
    have:=k (invA5.getD 0 []) 1 0 0 0 0 (atIndex vNull 0) uBYl;simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this;linear_combination this - (η (atIndex vNull 0) * a) * CharTwo.two_eq_zero (R:=F)
  have n:b = η (atIndex vNull 1) * a:=by
    have:=k (invA5.getD 1 []) 0 1 0 0 0 (atIndex vNull 1) uBYm;simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this;linear_combination this - (η (atIndex vNull 1) * a) * CharTwo.two_eq_zero (R:=F)
  have o:c = η (atIndex vNull 2) * a:=by
    have:=k (invA5.getD 2 []) 0 0 1 0 0 (atIndex vNull 2) uBYn;simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this;linear_combination this - (η (atIndex vNull 2) * a) * CharTwo.two_eq_zero (R:=F)
  have e3:g = η (atIndex vNull 3) * a:=by
    have:=k (invA5.getD 3 []) 0 0 0 1 0 (atIndex vNull 3) uBYo;simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this;linear_combination this - (η (atIndex vNull 3) * a) * CharTwo.two_eq_zero (R:=F)
  have p:e = η (atIndex vNull 4) * a:=by
    have:=k (invA5.getD 4 []) 0 0 0 0 1 (atIndex vNull 4) uBYp;simp only[map_one,map_zero,mul_one,mul_zero,add_zero,zero_add] at this;linear_combination this - (η (atIndex vNull 4) * a) * CharTwo.two_eq_zero (R:=F)
  rw[m,n,o,p] at l
  have q:a ^ 7 * η (atIndex vNull 1 * atIndex vNull 4 ^ 2 * atIndex vNull 2 ^ 4 +
      atIndex vNull 1 ^ 3 * 1 ^ 4 + atIndex vNull 0 * atIndex vNull 2 ^ 6) = 0:=by
    simp only[map_add,map_mul,map_pow,map_one];linear_combination l
  have r : η (atIndex vNull 1 * atIndex vNull 4 ^ 2 * atIndex vNull 2 ^ 4 +
      atIndex vNull 1 ^ 3 * 1 ^ 4 + atIndex vNull 0 * atIndex vNull 2 ^ 6) ≠ 0 :=
    (map_ne_zero η).mpr uBYt
  have s:a = 0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp q).resolve_right r);simp[m,n,o,e3,p,s]
private def rs6:Fin 5 -> ℕ
  | 0=>128 | 1=>64 | 2=>32 | 3=>16 | 4=>8
private lemma uBc3 :
    ∀ ri:Fin 5,∀ d:Fin 3,∀ i:Fin 9,∀ j:Fin 5,
      j.val <= 2 * d.val ->
      (2 ^ i.val + j.val) % 256 = rs6 ri + 2 * d.val ->
      2 ^ i.val = rs6 ri /\ j.val = 2 * d.val:=by
  have a : ∀ r:Fin 5,8 <= rs6 r /\ 8 ∣ rs6 r:=by decide
  intro ri d i j hj he;obtain ⟨low,div⟩:=a ri;have b:=uA9N i;omega
lemma uCIN (η:BF64 →+* F)
    {g i p o m t:F[X]}(aj:g.natDegree <= 2)(aw:i.natDegree <= 2)(bg:p.natDegree <= 3)(bf:o.natDegree <= 3)(be:m.natDegree <= 3)(bh:t.natDegree <= 4)(bc:g ≠ 0 \/ i ≠ 0)(ay:let h:=linear η top61;let y:=linear η base61;let l:=linear η low6
      let E:=g * h ^ 2 + i * h + p;let P:=o * h ^ 2 + m * h + t
      (o ^ 256 + l * g ^ 256) * (P + y * E) ^ 2 +
      (m ^ 256 + l * i ^ 256) * E * (P + y * E) +
      (t ^ 256 + l * p ^ 256) * E ^ 2 = 0) : False:=by
  let h:=linear η top61;let y:=linear η base61;let l:=linear η low6;let E:=g * h ^ 2 + i * h + p;let P:=o * h ^ 2 + m * h + t;have ai:LinSup 0 5 h:=u7f η top61 5 (by decide)
  have ab:LinSup 1 6 (h ^ 2):=linSup_sq ai;have aa:LinSup 2 7 (h ^ 4):=uAhz ai;have ag:LinSup 0 7 y:=u7f η base61 7 (by decide)
  have af:LinSup 1 8 (y ^ 2):=linSup_sq ag;have w:LinSup 0 7 l:=u7f η low6 7 (by decide)
  have aO : (2:F[X]) = 0:=CharTwo.two_eq_zero
  have x {u v P0:F[X]} {lo hi q s D:ℕ} (ri:Fin 5) (hs:s <= 5) (hD:D <= 8)
      (hhi:hi <= 8) (dv:v.natDegree <= D) (hP:LinSup lo hi P0) :
      (u ^ 256 * v * P0).coeff (256 * q + (rs5 ri + s)) = 0:=by
    apply uAD9 dv (by fin_cases ri <;> simp[rs5] <;> omega)
    intro e d hd he;obtain ⟨k,_,hkh,rfl⟩:=hP e he;exact uBc5 ri ⟨s,by omega⟩ ⟨k,by omega⟩ ⟨d,by omega⟩
  have z {u v P1 P2:F[X]} {lo1 hi1 lo2 hi2 q s D:ℕ} (ri:Fin 5) (hs:s <= 5) (hD:D <= 6)
      (h1:hi1 <= 8) (h2:hi2 <= 8) (dv:v.natDegree <= D)
      (hP1:LinSup lo1 hi1 P1) (hP2:LinSup lo2 hi2 P2) :
      (u ^ 256 * v * (P1 * P2)).coeff (256 * q + (rs5 ri + s)) = 0:=by
    apply uAD9 dv (by fin_cases ri <;> simp[rs5] <;> omega)
    intro e d hd he;obtain ⟨e1,e2,he12,hp1,hp2⟩:=factor he;obtain ⟨k1,_,hk1,rfl⟩:=hP1 e1 hp1;obtain ⟨k2,_,hk2,rfl⟩:=hP2 e2 hp2;rw[<- he12];exact uBc6 ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨d,by omega⟩
  have aR :
      g ^ 256 * g ^ 2 * (l * y ^ 2 * h ^ 4) +
      g ^ 256 * i ^ 2 * (l * y ^ 2 * h ^ 2) +
      i ^ 256 * g ^ 2 * (l * y * h ^ 4) +
      i ^ 256 * i ^ 2 * (l * y * h ^ 2) +
      i ^ 256 * (g * m + i * o) * (l * h * h ^ 2) +
      (g ^ 256 * p ^ 2 * (l * y ^ 2) +
       g ^ 256 * o ^ 2 * (l * h ^ 4) +
       g ^ 256 * m ^ 2 * (l * h ^ 2) +
       g ^ 256 * t ^ 2 * l +
       o ^ 256 * g ^ 2 * (y ^ 2 * h ^ 4) +
       o ^ 256 * i ^ 2 * (y ^ 2 * h ^ 2) +
       o ^ 256 * p ^ 2 * y ^ 2 +
       o ^ 256 * o ^ 2 * h ^ 4 +
       o ^ 256 * m ^ 2 * h ^ 2 +
       o ^ 256 * t ^ 2 +
       i ^ 256 * p ^ 2 * (l * y) +
       i ^ 256 * (g * o) * (l * h ^ 4) +
       i ^ 256 * (g * t + i * m + p * o) * (l * h ^ 2) +
       i ^ 256 * (i * t + p * m) * (l * h) +
       i ^ 256 * (p * t) * l +
       m ^ 256 * g ^ 2 * (y * h ^ 4) +
       m ^ 256 * i ^ 2 * (y * h ^ 2) +
       m ^ 256 * p ^ 2 * y +
       m ^ 256 * (g * o) * h ^ 4 +
       m ^ 256 * (g * m + i * o) * (h * h ^ 2) +
       m ^ 256 * (g * t + i * m + p * o) * h ^ 2 +
       m ^ 256 * (i * t + p * m) * h +
       m ^ 256 * (p * t) +
       p ^ 256 * g ^ 2 * (l * h ^ 4) +
       p ^ 256 * i ^ 2 * (l * h ^ 2) +
       p ^ 256 * p ^ 2 * l +
       t ^ 256 * g ^ 2 * h ^ 4 +
       t ^ 256 * i ^ 2 * h ^ 2 +
       t ^ 256 * p ^ 2) = 0:=by
    have a5 : (P + y * E) ^ 2 = P ^ 2 + y ^ 2 * E ^ 2:=by
      linear_combination (P * y * E) * aO
    have a6:E ^ 2 = g ^ 2 * h ^ 4 + i ^ 2 * h ^ 2 + p ^ 2:=by
      unfold E;linear_combination (g * i * h ^ 3 + g * p * h ^ 2 + i * p * h) * aO
    have a7:P ^ 2 = o ^ 2 * h ^ 4 + m ^ 2 * h ^ 2 + t ^ 2:=by
      unfold P;linear_combination (o * m * h ^ 3 + o * t * h ^ 2 + m * t * h) * aO
    change (o ^ 256 + l * g ^ 256) * (P + y * E) ^ 2 +
      (m ^ 256 + l * i ^ 256) * E * (P + y * E) +
      (t ^ 256 + l * p ^ 256) * E ^ 2 = 0 at ay
    have a4 : (m ^ 256 + l * i ^ 256) * E * (P + y * E) =
        (m ^ 256 + l * i ^ 256) * E * P + (m ^ 256 + l * i ^ 256) * y * E ^ 2:=by ring
    rw[a5,a4,a6,a7] at ay;unfold E P at ay;linear_combination ay
  have ah : (g ^ 2).natDegree <= 4:=by rw[natDegree_pow];omega
  have ap : (i ^ 2).natDegree <= 4:=by rw[natDegree_pow];omega
  have ad : (p ^ 2).natDegree <= 6:=by rw[natDegree_pow];omega
  have au : (o ^ 2).natDegree <= 6:=by rw[natDegree_pow];omega
  have ar : (m ^ 2).natDegree <= 6:=by rw[natDegree_pow];omega
  have av : (t ^ 2).natDegree <= 8:=by rw[natDegree_pow];omega
  have aF : (g * o).natDegree <= 5:=natDegree_mul_le.trans (by omega)
  have am : (g * m + i * o).natDegree <= 5 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have aH : (g * t + i * m + p * o).natDegree <= 6 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))
  have aG : (i * t + p * m).natDegree <= 6 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have aN : (p * t).natDegree <= 7:=natDegree_mul_le.trans (by omega)
  have aJ (s:ℕ) (hs:s <= 5) (ha2:g.natDegree <= s / 2) (ha1:i.natDegree <= s / 2)
      (h5 : (g * m + i * o).natDegree <= s) (q:ℕ) :
      g.coeff q ^ 256 * (g ^ 2).coeff s = 0 /\
      i.coeff q ^ 256 * (i ^ 2).coeff s = 0 /\
      i.coeff q ^ 256 * (g * m + i * o).coeff s = 0:=by
    have aT : (g ^ 2).natDegree <= 2 * (s / 2):=by rw[natDegree_pow];omega
    have aS : (i ^ 2).natDegree <= 2 * (s / 2):=by rw[natDegree_pow];omega
    have a8 (ri:Fin 5) :
        (g.coeff q ^ 256 * (g ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 0) +
        (g.coeff q ^ 256 * (i ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 1) +
        (i.coeff q ^ 256 * (g ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 2) +
        (i.coeff q ^ 256 * (i ^ 2).coeff s) * η (atIndex (mat5.getD ri.val []) 3) +
        (i.coeff q ^ 256 * (g * m + i * o).coeff s) * η (atIndex (mat5.getD ri.val []) 4) = 0:=by
      have hz:=congrArg (fun f:F[X]=>f.coeff (256 * q + (rs5 ri + s))) aR
      rw[coeff_zero] at hz;have ae:rs5 ri + s < 256:=by fin_cases ri <;> simp[rs5] <;> omega
      have an {u v P1 P2 P3:F[X]} {lo1 hi1 lo2 hi2 lo3 hi3:ℕ}
          (dv:v.natDegree <= 2 * (s / 2))
          (h1:hi1 <= 7) (h2:hi2 <= 8) (h3:hi3 <= 7)
          (hP1:LinSup lo1 hi1 P1) (hP2:LinSup lo2 hi2 P2) (hP3:LinSup lo3 hi3 P3) :
          (u ^ 256 * v * (P1 * P2 * P3)).coeff (256 * q + (rs5 ri + s)) =
            u.coeff q ^ 256 * v.coeff s * (P1 * P2 * P3).coeff (rs5 ri):=by
        by_cases ax:s <= 2 * (s / 2)
        . exact uwf dv ax ae (by
            intro e d hd he hmod;obtain ⟨e12,e3,h123,h12,h3⟩:=factor he;obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12;obtain ⟨k1,_,hk1,rfl⟩:=hP1 e1 h1;obtain ⟨k2,_,hk2,rfl⟩:=hP2 e2 h2;obtain ⟨k3,_,hk3,rfl⟩:=hP3 e3 h3;rw[<- h123,<- h12'] at hmod ⊢;exact uAad ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd hmod)
        . have bd:v.coeff s = 0:=coeff_eq_zero_of_natDegree_lt (by omega)
          rw[bd,mul_zero,zero_mul];apply uAD9 dv ae;intro e d hd he hmod;obtain ⟨e12,e3,h123,h12,h3⟩:=factor he;obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12;obtain ⟨k1,_,hk1,rfl⟩:=hP1 e1 h1;obtain ⟨k2,_,hk2,rfl⟩:=hP2 e2 h2;obtain ⟨k3,_,hk3,rfl⟩:=hP3 e3 h3;rw[<- h123,<- h12'] at hmod;have a0:=(uAad ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd hmod).2
          dsimp only at a0;omega
      have s0:=an (u:=g) (v:=g ^ 2) aT le_rfl le_rfl le_rfl w af aa;have s1:=an (u:=g) (v:=i ^ 2) aS le_rfl le_rfl (by decide) w af ab
      have s2:=an (u:=i) (v:=g ^ 2) aT le_rfl (by decide) le_rfl w ag aa
      have s3:=an (u:=i) (v:=i ^ 2) aS le_rfl (by decide) (by decide) w ag ab
      have s4:=uwf (u:=i) (v:=g * m + i * o) (P:=l * h * h ^ 2)
        (q:=q) (r:=rs5 ri) (s:=s) (D:=s) h5 le_rfl ae (by
          intro e d hd he hmod;obtain ⟨e12,e3,h123,h12,h3⟩:=factor he;obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12;obtain ⟨k1,_,hk1,rfl⟩:=w e1 h1;obtain ⟨k2,_,hk2,rfl⟩:=ai e2 h2;obtain ⟨k3,_,hk3,rfl⟩:=ab e3 h3;rw[<- h123,<- h12'] at hmod ⊢;exact uBc4 ri ⟨s,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨d,by omega⟩ hd hmod)
      have aK : (o ^ 256 * t ^ 2).coeff (256 * q + (rs5 ri + s)) = 0 :=
        uxx av ae (by fin_cases ri <;> simp[rs5] <;> omega)
      have aL : (m ^ 256 * (p * t)).coeff (256 * q + (rs5 ri + s)) = 0 :=
        uxx aN ae (by fin_cases ri <;> simp[rs5] <;> omega)
      have aM : (t ^ 256 * p ^ 2).coeff (256 * q + (rs5 ri + s)) = 0 :=
        uxx ad ae (by fin_cases ri <;> simp[rs5] <;> omega)
      simp only[coeff_add,s0,s1,s2,s3,s4,aK,aL,aM,
        z ri hs (by decide) (by decide) (by decide) ad w af,
        z ri hs (by decide) (by decide) (by decide) au w aa,
        z ri hs (by decide) (by decide) (by decide) ar w ab,
        x ri hs (by decide) (by decide) av w,
        z ri hs (by decide) (by decide) (by decide) ah af aa,
        z ri hs (by decide) (by decide) (by decide) ap af ab,
        x ri hs (by decide) (by decide) ad af,
        x ri hs (by decide) (by decide) au aa,
        x ri hs (by decide) (by decide) ar ab,
        z ri hs (by decide) (by decide) (by decide) ad w ag,
        z ri hs (by decide) (by decide) (by decide) aF w aa,
        z ri hs (by decide) (by decide) (by decide) aH w ab,
        z ri hs (by decide) (by decide) (by decide) aG w ai,
        x ri hs (by decide) (by decide) aN w,
        z ri hs (by decide) (by decide) (by decide) ah ag aa,
        z ri hs (by decide) (by decide) (by decide) ap ag ab,
        x ri hs (by decide) (by decide) ad ag,
        x ri hs (by decide) (by decide) aF aa,
        z ri hs (by decide) (by decide) (by decide) am ai ab,
        x ri hs (by decide) (by decide) aH ab,
        x ri hs (by decide) (by decide) aG ai,
        z ri hs (by decide) (by decide) (by decide) ah w aa,
        z ri hs (by decide) (by decide) (by decide) ap w ab,
        x ri hs (by decide) (by decide) ad w,
        x ri hs (by decide) (by decide) ah aa,
        x ri hs (by decide) (by decide) ap ab,
        add_zero] at hz
      have al (a b c:ℕ) (ha:a < b) (hb:b < c) (hr:rs5 ri = 2 ^ a + 2 ^ b + 2 ^ c) :
          (l * y ^ 2 * h ^ 4).coeff (rs5 ri) = η (m3 low6 0 base61 1 top61 2 a b c) /\
          (l * y ^ 2 * h ^ 2).coeff (rs5 ri) = η (m3 low6 0 base61 1 top61 1 a b c) /\
          (l * y * h ^ 4).coeff (rs5 ri) = η (m3 low6 0 base61 0 top61 2 a b c) /\
          (l * y * h ^ 2).coeff (rs5 ri) = η (m3 low6 0 base61 0 top61 1 a b c) /\
          (l * h * h ^ 2).coeff (rs5 ri) = η (m3 low6 0 top61 0 top61 1 a b c):=by
        rw[hr];refine ⟨?_,?_,?_,?_,?_⟩
        . simpa [l,y,h] using uABe η low6 0 7 (by decide) base61 1 7 (by decide) top61 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,y,h] using uABe η low6 0 7 (by decide) base61 1 7 (by decide) top61 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,y,h] using uABe η low6 0 7 (by decide) base61 0 7 (by decide) top61 2 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,y,h] using uABe η low6 0 7 (by decide) base61 0 7 (by decide) top61 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
        . simpa [l,h] using uABe η low6 0 7 (by decide) top61 0 5 (by decide) top61 1 5 (by decide) (by decide) (by decide) (by decide) ha hb
      fin_cases ri
      . obtain ⟨e0,e1,e2,e3,e4⟩:=al 5 6 7 (by decide) (by decide) (by decide)
        simp only[mat5,row5,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=al 4 6 7 (by decide) (by decide) (by decide)
        simp only[mat5,row5,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=al 4 5 7 (by decide) (by decide) (by decide)
        simp only[mat5,row5,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=al 3 6 7 (by decide) (by decide) (by decide)
        simp only[mat5,row5,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
      . obtain ⟨e0,e1,e2,e3,e4⟩:=al 3 5 7 (by decide) (by decide) (by decide)
        simp only[mat5,row5,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.getD_some,e0,e1,e2,e3,e4] at hz ⊢;exact hz
    exact solve5 η _ _ _ _ _ a8
  have aB (u:F[X]) (d:ℕ) (_hd:u.natDegree <= d) : (u ^ 2).coeff (2 * d) = u.coeff d ^ 2:=by
    have eq:u = ∑ n ∈ u.support,monomial n (u.coeff n):=u.sum_monomial_eq.symm
    conv_lhs=>rw[eq]
    rw[show (2:ℕ) = 2 ^ 1 by decide,sum_pow_char_pow,finsetSum_coeff]
    by_cases hm:d ∈ u.support
    . rw[Finset.sum_eq_single d]
      . simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_pos (Nat.mul_comm d (2 ^ 1))]
      . intro b _ hb
        simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg (show b * 2 ^ 1 ≠ 2 ^ 1 * d by omega)]
      . intro h';exact absurd hm h'
    . rw[Finset.sum_eq_zero]
      . have hz:u.coeff d = 0:=notMem_support_iff.mp hm
        rw[hz,zero_pow (by decide : (2:ℕ) ^ 1 ≠ 0)]
      . intro b hb
        have bb:b * 2 ^ 1 ≠ 2 ^ 1 * d:=fun heq=>hm ((show b = d by omega) ▸ hb)
        simp only[monomial_pow,coeff_monomial,Finsupp.single_apply,if_neg bb]
  have ac (u:F[X]) (d:ℕ) (hd:u.natDegree <= d + 1) (hz:u.coeff (d + 1) = 0) :
      u.natDegree <= d:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn
    by_cases he:n = d + 1
    . rw[he,hz]
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have az (s:ℕ) (hs:s <= 5) (ha2:g.natDegree <= s / 2) (ha1:i.natDegree <= s / 2)
      (h5 : (g * m + i * o).natDegree <= s) (ax : 2 * (s / 2) = s) :
      g.coeff (s / 2) = 0 /\ i.coeff (s / 2) = 0:=by
    constructor
    . have h:=(aJ s hs ha2 ha1 h5 (s / 2)).1
      have a1:=aB g (s / 2) ha2;rw[ax] at a1;rw[a1,<- pow_add] at h;exact eq_zero_of_pow_eq_zero h
    . have h:=(aJ s hs ha2 ha1 h5 (s / 2)).2.1
      have a1:=aB i (s / 2) ha1;rw[ax] at a1;rw[a1,<- pow_add] at h;exact eq_zero_of_pow_eq_zero h
  by_cases aI:i = 0
  .
    subst aI;have aY:g ≠ 0:=bc.resolve_right (not_not.mpr rfl)
    have aA (d:ℕ) (hd:d <= 2) (hdeg:g.natDegree <= d) : g.coeff d = 0:=by
      have hz:=congrArg (fun f:F[X]=>f.coeff (256 * d + (rs5 0 + 2 * d))) aR
      rw[coeff_zero] at hz;have ae:rs5 0 + 2 * d < 256:=by simp[rs5];omega
      have a3 : (g ^ 2).natDegree <= 2 * d:=by rw[natDegree_pow];omega
      have s0:=uwf (u:=g) (v:=g ^ 2) (P:=l * y ^ 2 * h ^ 4)
        (q:=d) (r:=rs5 0) (s:=2 * d) (D:=2 * d) a3 le_rfl ae (by
          intro e j hj he hmod;obtain ⟨e12,e3,h123,h12,h3⟩:=factor he;obtain ⟨e1,e2,h12',h1,h2⟩:=factor h12;obtain ⟨k1,_,hk1,rfl⟩:=w e1 h1;obtain ⟨k2,_,hk2,rfl⟩:=af e2 h2;obtain ⟨k3,_,hk3,rfl⟩:=aa e3 h3;rw[<- h123,<- h12'] at hmod ⊢;exact uAad 0 ⟨2 * d,by omega⟩ ⟨k1,by omega⟩ ⟨k2,by omega⟩ ⟨k3,by omega⟩ ⟨j,by omega⟩ (by dsimp;omega) hmod)
      have aK : (o ^ 256 * t ^ 2).coeff (256 * d + (rs5 0 + 2 * d)) = 0 :=
        uxx av ae (by simp[rs5];omega)
      have aL : (m ^ 256 * (p * t)).coeff (256 * d + (rs5 0 + 2 * d)) = 0 :=
        uxx aN ae (by simp[rs5];omega)
      have aM : (t ^ 256 * p ^ 2).coeff (256 * d + (rs5 0 + 2 * d)) = 0 :=
        uxx ad ae (by simp[rs5];omega)
      have aC : (g * m).natDegree <= 5:=by simpa only[zero_mul,add_zero] using am
      have aX : (g * t + p * o).natDegree <= 6:=by simpa only[zero_mul,add_zero] using aH
      have aW : (p * m).natDegree <= 6:=by simpa only[zero_mul,zero_add] using aG
      simp only[zero_pow (by decide : (256:ℕ) ≠ 0),zero_pow (by decide : (2:ℕ) ≠ 0),
        zero_mul,mul_zero,zero_add,add_zero,coeff_add,s0,aK,aL,aM,
        z (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) (by decide) ad w af,
        z (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) (by decide) au w aa,
        z (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) (by decide) ar w ab,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) av w,
        z (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) (by decide) ah af aa,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) ad af,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) au aa,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) ar ab,
        z (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) (by decide) ah ag aa,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) ad ag,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) aF aa,
        z (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) (by decide) aC ai ab,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) aX ab,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) aW ai,
        z (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) (by decide) ah w aa,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) ad w,
        x (q:=d) (s:=2 * d) 0 (by omega) (by decide) (by decide) ah aa] at hz
      have aZ : (l * y ^ 2 * h ^ 4).coeff (rs5 0) ≠ 0:=by
        rw[show rs5 0 = 2 ^ 5 + 2 ^ 6 + 2 ^ 7 by decide]
        have:=uABe η low6 0 7 (by decide) base61 1 7 (by decide) top61 2 5 (by decide) (by decide) (by decide) (by decide) (by decide : 5 < 6) (by decide : 6 < 7)
        rw[show l * y ^ 2 * h ^ 4 = (linear η low6) ^ (2 ^ 0) * (linear η base61) ^ (2 ^ 1) * (linear η top61) ^ (2 ^ 2) by simp[l,y,h],this]
        exact (map_ne_zero η).mpr (by decide +kernel)
      have a1:g.coeff d ^ 256 * (g ^ 2).coeff (2 * d) = 0:=(mul_eq_zero.mp hz).resolve_right aZ;rw[aB g d hdeg,<- pow_add] at a1;exact eq_zero_of_pow_eq_zero a1
    have h2:g.coeff 2 = 0:=aA 2 (by decide) aj
    have d1:g.natDegree <= 1:=ac g 1 aj h2;have h1:g.coeff 1 = 0:=aA 1 (by decide) d1
    have a9:g.natDegree <= 0:=ac g 0 d1 h1;have h0:g.coeff 0 = 0:=aA 0 (by decide) a9
    apply aY;ext n;rcases n with _ | _ | _ | n
    . exact h0
    . exact h1
    . exact h2
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have ak (s:ℕ) (hs:s <= 5) (ha2:g.natDegree <= s / 2) (ha1:i.natDegree <= s / 2)
      (h5 : (g * m + i * o).natDegree <= s) : (g * m + i * o).coeff s = 0:=by
    have h:=(aJ s hs ha2 ha1 h5 i.natDegree).2.2;have ba:i.coeff i.natDegree ^ 256 ≠ 0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr aI);exact (mul_eq_zero.mp h).resolve_left ba
  have k5:=ak 5 (by decide) aj aw am
  have aE : (g * m + i * o).natDegree <= 4:=ac _ 4 am k5;obtain ⟨a2_2,a1_2⟩:=az 4 (by decide) aj aw aE rfl
  have k4:=ak 4 (by decide) aj aw aE
  have aq:g.natDegree <= 1:=ac g 1 aj a2_2;have ao:i.natDegree <= 1:=ac i 1 aw a1_2;have aV : (g * m + i * o).natDegree <= 3:=ac _ 3 aE k4;have k3:=ak 3 (by decide) aq ao aV
  have aD : (g * m + i * o).natDegree <= 2:=ac _ 2 aV k3;obtain ⟨a2_1,a1_1⟩:=az 2 (by decide) aq ao aD rfl
  have k2:=ak 2 (by decide) aq ao aD
  have aQ:g.natDegree <= 0:=ac g 0 aq a2_1;have aP:i.natDegree <= 0:=ac i 0 ao a1_1;have aU : (g * m + i * o).natDegree <= 1:=ac _ 1 aD k2;have k1:=ak 1 (by decide) aQ aP aU
  have aC : (g * m + i * o).natDegree <= 0:=ac _ 0 aU k1;obtain ⟨_,a1_0⟩:=az 0 (by decide) aQ aP aC rfl
  apply aI;ext n;rcases n with _ | _ | _ | n
  . exact a1_0
  . exact a1_1
  . exact a1_2
  . exact coeff_eq_zero_of_natDegree_lt (by omega)
lemma uBSv (η:BF64 →+* F)
    {c i g m:F[X]}(z:c.natDegree <= 2)(av:i.natDegree <= 2)(au:g.natDegree <= 2)(a6:m.natDegree <= 3)(ay:c ≠ 0)(aa:let h:=linear η top61;let y:=linear η base61;let l:=linear η low6
      let P:=i * h ^ 2 + g * h + m
      i ^ 256 * (P + y * c) ^ 2 +
      g ^ 256 * c * (P + y * c) +
      (m ^ 256 + l * c ^ 256) * c ^ 2 = 0) : False:=by
  let h:=linear η top61;let y:=linear η base61;let l:=linear η low6;let P:=i * h ^ 2 + g * h + m;have ab:LinSup 0 5 h:=u7f η top61 5 (by decide)
  have aA:LinSup 1 6 (h ^ 2):=linSup_sq ab;have a2:LinSup 2 7 (h ^ 4):=uAhz ab;have aj:LinSup 0 7 y:=u7f η base61 7 (by decide)
  have a4:LinSup 1 8 (y ^ 2):=linSup_sq aj;have aB:LinSup 0 7 l:=u7f η low6 7 (by decide)
  have aS : (2:F[X]) = 0:=CharTwo.two_eq_zero
  have ao :
      i ^ 256 * i ^ 2 * h ^ 4 +
      i ^ 256 * c ^ 2 * y ^ 2 +
      g ^ 256 * c ^ 2 * y +
      c ^ 256 * c ^ 2 * l +
      i ^ 256 * g ^ 2 * h ^ 2 +
      g ^ 256 * (c * i) * h ^ 2 +
      g ^ 256 * (c * g) * h +
      (i ^ 256 * m ^ 2 + g ^ 256 * (c * m) + m ^ 256 * c ^ 2) = 0:=by
    have aX : (P + y * c) ^ 2 = i ^ 2 * h ^ 4 + g ^ 2 * h ^ 2 + m ^ 2 + y ^ 2 * c ^ 2:=by
      unfold P;linear_combination (i * g * h ^ 3 + i * m * h ^ 2 + g * m * h + P * y * c) * aS
    change i ^ 256 * (P + y * c) ^ 2 + g ^ 256 * c * (P + y * c) +
      (m ^ 256 + l * c ^ 256) * c ^ 2 = 0 at aa
    rw[aX] at aa;unfold P at aa;linear_combination aa
  have ac (u v:F[X]) (d:ℕ) (hu:u.natDegree <= d) (hv:v.natDegree <= d) :
      (u * v).coeff (2 * d) = u.coeff d * v.coeff d:=by
    rw[coeff_mul,Finset.sum_eq_single (d,d)]
    . rintro ⟨a,b⟩ mem ne
      have a8:a + b = 2 * d:=Finset.mem_antidiagonal.mp mem
      by_cases ha:a = d
      . have hb:b ≠ d:=fun h=>ne (Prod.ext ha h)
        omega
      . by_cases a7:a < d
        . rw[coeff_eq_zero_of_natDegree_lt (hv.trans_lt (by omega)),mul_zero]
        . rw[coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega)),zero_mul]
    . intro h';exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h'
  have t (u:F[X]) (d:ℕ) (hd:u.natDegree <= d) : (u ^ 2).coeff (2 * d) = u.coeff d ^ 2:=by
    rw[_root_.sq,_root_.sq];exact ac u u d hd hd
  have p (u:F[X]) (d:ℕ) (hd:u.natDegree <= d + 1) (hz:u.coeff (d + 1) = 0) :
      u.natDegree <= d:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn
    by_cases he:n = d + 1
    . rw[he,hz]
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have aG : (m ^ 2).natDegree <= 6:=by rw[natDegree_pow];omega
  have ax : (c * m).natDegree <= 5:=natDegree_mul_le.trans (by omega)
  have x : (c ^ 2).natDegree <= 4:=by rw[natDegree_pow];omega
  by_cases ar:i = 0
  . subst ar
    have aF : (c * g).natDegree <= 4:=natDegree_mul_le.trans (by omega)
    have ad (q s:ℕ) (hs:s <= 4) : c.coeff q ^ 256 * (c ^ 2).coeff s = 0:=by
      have ap (ri:Fin 2) :
          (g.coeff q ^ 256 * (c ^ 2).coeff s) * y.coeff (if ri = 0 then 128 else 64) +
          (c.coeff q ^ 256 * (c ^ 2).coeff s) * l.coeff (if ri = 0 then 128 else 64) = 0:=by
        let r:=if ri = 0 then 128 else 64;have o:r + s < 256:=by fin_cases ri <;> simp[r] <;> omega
        have hz:=congrArg (fun f:F[X]=>f.coeff (256 * q + (r + s))) ao
        rw[coeff_zero] at hz
        have ak {P0:F[X]} (hP:LinSup 0 7 P0) :
            ∀ e j:ℕ,j <= 4 -> P0.coeff e ≠ 0 -> (e + j) % 256 = r + s -> e = r /\ j = s:=by
          intro e j hj he hmod;obtain ⟨k,_,hk,rfl⟩:=hP e he
          fin_cases ri
          . change (2 ^ k + j) % 256 = 128 + s at hmod
            change 2 ^ k = 128 /\ j = s
            interval_cases k <;> omega
          . change (2 ^ k + j) % 256 = 64 + s at hmod
            change 2 ^ k = 64 /\ j = s
            interval_cases k <;> omega
        have sy:=uwf (u:=g) (v:=c ^ 2) (P:=y) (q:=q) x hs o (ak aj);have sl:=uwf (u:=c) (v:=c ^ 2) (P:=l) (q:=q) x hs o (ak aB)
        have a3 : (g ^ 256 * (c * g) * h).coeff (256 * q + (r + s)) = 0:=by
          apply uAD9 aF o;intro e j hj he;obtain ⟨k,_,hk,rfl⟩:=ab e he;have : 2 ^ k <= 32:=Nat.pow_le_pow_right (by decide) hk
          have az : 2 ^ k + j < 256:=by omega
          fin_cases ri
          . change (2 ^ k + j) % 256 ≠ 128 + s;rw[Nat.mod_eq_of_lt az];omega
          . change (2 ^ k + j) % 256 ≠ 64 + s;rw[Nat.mod_eq_of_lt az];omega
        have ah : (g ^ 256 * (c * m)).coeff (256 * q + (r + s)) = 0 :=
          uxx ax o (by fin_cases ri <;> simp[r] <;> omega)
        have ai : (m ^ 256 * c ^ 2).coeff (256 * q + (r + s)) = 0 :=
          uxx x o (by fin_cases ri <;> simp[r] <;> omega)
        simp only[zero_pow (by decide : (256:ℕ) ≠ 0),zero_pow (by decide : (2:ℕ) ≠ 0),
          zero_mul,mul_zero,zero_add,add_zero,coeff_add,sy,sl,a3,ah,ai] at hz
        exact hz
      have e7:=ap 0;have e6:=ap 1;simp only[↓reduceIte,Fin.isValue,Fin.reduceEq] at e7 e6;have aZ:y.coeff 128 = η (cAt base61 0 7):=by simpa [y] using uyz η base61 0 7
      have aY:y.coeff 64 = η (cAt base61 0 6):=by simpa [y] using uyz η base61 0 6
      have aV:l.coeff 128 = η (cAt low6 0 7):=by simpa [l] using uyz η low6 0 7
      have aU:l.coeff 64 = η (cAt low6 0 6):=by simpa [l] using uyz η low6 0 6
      rw[aZ,aV] at e7;rw[aY,aU] at e6
      have aH : (c.coeff q ^ 256 * (c ^ 2).coeff s) *
          η (cAt base61 0 7 * cAt low6 0 6 + cAt base61 0 6 * cAt low6 0 7) = 0:=by
        have aT : (2:F) = 0:=CharTwo.two_eq_zero;simp only[map_add,map_mul]
        linear_combination η (cAt base61 0 7) * e6 - η (cAt base61 0 6) * e7 +
          (c.coeff q ^ 256 * (c ^ 2).coeff s * η (cAt base61 0 6) * η (cAt low6 0 7)) * aT
      exact (mul_eq_zero.mp aH).resolve_right ((map_ne_zero η).mpr uBYk)
    have c2:c.coeff 2 = 0:=by
      have h:=ad 2 4 (by decide)
      rw[t c 2 z] at h;exact eq_zero_of_pow_eq_zero (show c.coeff 2 ^ 258 = 0 by linear_combination h)
    have aw:c.natDegree <= 1:=p c 1 z c2
    have c1:c.coeff 1 = 0:=by
      have h:=ad 1 2 (by decide)
      rw[t c 1 aw] at h;exact eq_zero_of_pow_eq_zero (show c.coeff 1 ^ 258 = 0 by linear_combination h)
    have aK:c.natDegree <= 0:=p c 0 aw c1
    have aR:c.coeff 0 = 0:=by
      have h:=ad 0 0 (by decide)
      rw[t c 0 aK] at h;exact eq_zero_of_pow_eq_zero (show c.coeff 0 ^ 258 = 0 by linear_combination h)
    apply ay;ext n;rcases n with _ | _ | _ | n
    . exact aR
    . exact c1
    . exact c2
    . exact coeff_eq_zero_of_natDegree_lt (by omega)
  have ae (d:ℕ) (hd:d <= 2) (hb2:i.natDegree <= d) (hb1:g.natDegree <= d)
      (hc:c.natDegree <= d) :
      i.coeff d = 0 /\ g.coeff d = 0 /\ c.coeff d = 0:=by
    have ag (q:ℕ) :
        i.coeff q ^ 256 * i.coeff d ^ 2 = 0 /\
        i.coeff q ^ 256 * c.coeff d ^ 2 = 0 /\
        g.coeff q ^ 256 * c.coeff d ^ 2 = 0 /\
        c.coeff q ^ 256 * c.coeff d ^ 2 = 0 /\
        (i.coeff q ^ 256 * g.coeff d ^ 2 + g.coeff q ^ 256 * (c.coeff d * i.coeff d)) = 0 /\
        g.coeff q ^ 256 * (c.coeff d * g.coeff d) = 0:=by
      have aP (ri:Fin 5) :
          (i.coeff q ^ 256 * i.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 0) +
          (i.coeff q ^ 256 * c.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 1) +
          (g.coeff q ^ 256 * c.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 2) +
          (c.coeff q ^ 256 * c.coeff d ^ 2) * η (atIndex (mat56.getD ri.val []) 3) +
          (i.coeff q ^ 256 * g.coeff d ^ 2 + g.coeff q ^ 256 * (c.coeff d * i.coeff d)) *
            η (atIndex (mat56.getD ri.val []) 4) +
          (g.coeff q ^ 256 * (c.coeff d * g.coeff d)) *
            η (atIndex (mat56.getD ri.val []) 5) = 0:=by
        have o:rs6 ri + 2 * d < 256:=by fin_cases ri <;> simp[rs6] <;> omega
        have hz:=congrArg (fun f:F[X]=>f.coeff (256 * q + (rs6 ri + 2 * d))) ao
        rw[coeff_zero] at hz
        have cl {lo hi:ℕ} {P0:F[X]} (hhi:hi <= 8) (hP:LinSup lo hi P0) :
            ∀ e j:ℕ,j <= 2 * d -> P0.coeff e ≠ 0 -> (e + j) % 256 = rs6 ri + 2 * d ->
              e = rs6 ri /\ j = 2 * d:=by
          intro e j hj he hmod;obtain ⟨k,_,hk,rfl⟩:=hP e he;exact uBc3 ri ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨j,by omega⟩ hj hmod
        have aJ : (i ^ 2).natDegree <= 2 * d:=by rw[natDegree_pow];omega
        have aI : (g ^ 2).natDegree <= 2 * d:=by rw[natDegree_pow];omega
        have af : (c ^ 2).natDegree <= 2 * d:=by rw[natDegree_pow];omega
        have aM : (c * i).natDegree <= 2 * d:=natDegree_mul_le.trans (by omega)
        have aL : (c * g).natDegree <= 2 * d:=natDegree_mul_le.trans (by omega)
        have s0:=uwf (u:=i) (v:=i ^ 2) (P:=h ^ 4) (q:=q) aJ le_rfl o (cl (by decide) a2)
        have s1:=uwf (u:=i) (v:=c ^ 2) (P:=y ^ 2) (q:=q) af le_rfl o (cl (by decide) a4)
        have s2:=uwf (u:=g) (v:=c ^ 2) (P:=y) (q:=q) af le_rfl o (cl (by decide) aj)
        have s3:=uwf (u:=c) (v:=c ^ 2) (P:=l) (q:=q) af le_rfl o (cl (by decide) aB)
        have a0:=uwf (u:=i) (v:=g ^ 2) (P:=h ^ 2) (q:=q) aI le_rfl o (cl (by decide) aA)
        have a1:=uwf (u:=g) (v:=c * i) (P:=h ^ 2) (q:=q) aM le_rfl o (cl (by decide) aA)
        have s5:=uwf (u:=g) (v:=c * g) (P:=h) (q:=q) aL le_rfl o (cl (by decide) ab)
        have aQ : (i ^ 256 * m ^ 2).coeff (256 * q + (rs6 ri + 2 * d)) = 0 :=
          uxx aG o (by fin_cases ri <;> simp[rs6] <;> omega)
        have ah : (g ^ 256 * (c * m)).coeff (256 * q + (rs6 ri + 2 * d)) = 0 :=
          uxx ax o (by fin_cases ri <;> simp[rs6] <;> omega)
        have ai : (m ^ 256 * c ^ 2).coeff (256 * q + (rs6 ri + 2 * d)) = 0 :=
          uxx x o (by fin_cases ri <;> simp[rs6] <;> omega)
        simp only[coeff_add,s0,s1,s2,s3,a0,a1,s5,aQ,ah,ai,add_zero,
          t i d hb2,t g d hb1,t c d hc,
          ac c i d hc hb2,ac c g d hc hb1] at hz
        have w (k:ℕ) (hr:rs6 ri = 2 ^ k) :
            (h ^ 4).coeff (rs6 ri) = η (cAt top61 2 k) /\
            (y ^ 2).coeff (rs6 ri) = η (cAt base61 1 k) /\
            y.coeff (rs6 ri) = η (cAt base61 0 k) /\
            l.coeff (rs6 ri) = η (cAt low6 0 k) /\
            (h ^ 2).coeff (rs6 ri) = η (cAt top61 1 k) /\
            h.coeff (rs6 ri) = η (cAt top61 0 k):=by
          rw[hr];refine ⟨?_,?_,?_,?_,?_,?_⟩
          . simpa [h] using uyz η top61 2 k
          . simpa [y] using uyz η base61 1 k
          . simpa [y] using uyz η base61 0 k
          . simpa [l] using uyz η low6 0 k
          . simpa [h] using uyz η top61 1 k
          . simpa [h] using uyz η top61 0 k
        fin_cases ri
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=w 7 (by decide)
          simp only[mat56,row6,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=w 6 (by decide)
          simp only[mat56,row6,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=w 5 (by decide)
          simp only[mat56,row6,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=w 4 (by decide)
          simp only[mat56,row6,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
        . obtain ⟨e0,e1,e2,e3,e4,e5⟩:=w 3 (by decide)
          simp only[mat56,row6,atIndex,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
            Option.getD_some,e0,e1,e2,e3,e4,e5] at hz ⊢;linear_combination hz
      have a5 :
          (i.coeff q ^ 256 * c.coeff d ^ 2) *
            (i.coeff q ^ 256 * g.coeff d ^ 2 + g.coeff q ^ 256 * (c.coeff d * i.coeff d)) ^ 2 *
            (g.coeff q ^ 256 * c.coeff d ^ 2) ^ 4 +
          (i.coeff q ^ 256 * c.coeff d ^ 2) ^ 3 *
            (g.coeff q ^ 256 * (c.coeff d * g.coeff d)) ^ 4 +
          (i.coeff q ^ 256 * i.coeff d ^ 2) *
            (g.coeff q ^ 256 * c.coeff d ^ 2) ^ 6 = 0:=by
        have h2 : (2:F) = 0:=CharTwo.two_eq_zero
        linear_combination
          (i.coeff q ^ 256 * g.coeff d ^ 2 * g.coeff q ^ 256 * c.coeff d * i.coeff d *
            i.coeff q ^ 256 * c.coeff d ^ 2 * (g.coeff q ^ 256 * c.coeff d ^ 2) ^ 4 +
           i.coeff q ^ 768 * g.coeff q ^ 1024 * g.coeff d ^ 4 * c.coeff d ^ 10 +
           i.coeff q ^ 256 * g.coeff q ^ 1536 * i.coeff d ^ 2 * c.coeff d ^ 12) * h2
      exact uBN1 η _ _ _ _ _ _ aP a5
    have aq:i.coeff d = 0:=by
      have h:=(ag d).1;rw[<- pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have aO:c.coeff d = 0:=by
      have h:=(ag d).2.2.2.1;rw[<- pow_add] at h;exact eq_zero_of_pow_eq_zero h
    have aN:g.coeff d = 0:=by
      have h:=(ag i.natDegree).2.2.2.2.1;rw[aq,mul_zero,mul_zero,add_zero] at h;have aW:i.coeff i.natDegree ^ 256 ≠ 0:=pow_ne_zero _ (leadingCoeff_ne_zero.mpr ar);exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left aW)
    exact ⟨aq,aN,aO⟩
  obtain ⟨b2_2,b1_2,c0_2⟩:=ae 2 (by decide) av au z
  have am:=p i 1 av b2_2;have al:=p g 1 au b1_2;have an:=p c 1 z c0_2;obtain ⟨b2_1,b1_1,c0_1⟩:=ae 1 (by decide) am al an
  have aD:=p i 0 am b2_1;have aC:=p g 0 al b1_1;have aE:=p c 0 an c0_1;obtain ⟨_,_,c0_0⟩:=ae 0 (by decide) aD aC aE
  apply ay;ext n;rcases n with _ | _ | _ | n
  . exact c0_0
  . exact c0_1
  . exact c0_2
  . exact coeff_eq_zero_of_natDegree_lt (by omega)
end BitHelpers
end uADQ
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
