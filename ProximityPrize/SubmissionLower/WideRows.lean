import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.BevelHalt
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section TripleChain
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem gone{i:Coord}(h:weightedTotalDegree Fin.val H< i.val):pd i H=0:=by
 apply pderiv_eq_zero_of_notMem_vars
 intro hx
 obtain⟨x,hx,hi⟩:=(mem_vars_iff_mem_support _).mp hx
 have he:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
 have he':Finsupp.weight Fin.val x< i.val:=lt_of_le_of_lt he h
 change adI.ord x< i.val at he'
 rw[adI.ad8] at he'
 rw[Finsupp.mem_support_iff] at hi
 fin_cases i<;>simp at hi he'<;>omega
theorem uEI(i j q:Coord)(hw:Raw.index H≤6)(hp:6< i.val+j.val+q.val):
  pd i (pd j (pd q H))=0:=by
 apply gone
 have h:=(weightedTotalDegree_pderiv_le_sub Fin.val j (pd q H)).trans
  (Nat.sub_le_sub_right ((weightedTotalDegree_pderiv_le_sub Fin.val q H).trans
   (Nat.sub_le_sub_right hw _)) _)
 exact h.trans_lt (by omega)
theorem lp(i:Coord)(n:ℕ):pd i (aGg α^n)=0:=by
 rw[aGg,←map_pow,pderiv_C]
theorem l1(i:Coord):pd i (aGg α)=0:=by rw[aGg,pderiv_C]
theorem f44(i:Coord)(n:ℕ) [n.AtLeastTwo]:pd i (ofNat(n):ahI k)=0:=by
 rw[←map_ofNat cc,pderiv_C]
theorem uFD(i:Coord):
  pd 0 (aHn α β (xx i))=aGg α^1*aHn α β (pd 0 (xx i))+aHn α β (pd 1 (xx i)):=by
 fin_cases i<;>simp[aHp,aGe,aGg,pderiv_X,f44]<;>ring
theorem f40(P:ahI k):
  pd 0 (aHn α β P)=aGg α^1*aHn α β (pd 0 P)+aHn α β (pd 1 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,uFD]
  ring
theorem uFE(i:Coord):
  pd 1 (aHn α β (xx i))=aGg α^2*aHn α β (pd 0 (xx i))+(-2)*aHn α β (pd 2 (xx i)):=by
 fin_cases i<;>simp[aHp,aGe,aGg,pderiv_X,f44]<;>ring
theorem f41(P:ahI k):
  pd 1 (aHn α β P)=aGg α^2*aHn α β (pd 0 P)+(-2)*aHn α β (pd 2 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,uFE]
  ring
theorem uFF(i:Coord):
  pd 2 (aHn α β (xx i))=aGg α^3*aHn α β (pd 0 (xx i))+6*aHn α β (pd 3 (xx i)):=by
 fin_cases i<;>simp[aHp,aGe,aGg,pderiv_X,f44]<;>ring
theorem f42(P:ahI k):
  pd 2 (aHn α β P)=aGg α^3*aHn α β (pd 0 P)+6*aHn α β (pd 3 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,uFF]
  ring
theorem uFG(i:Coord):
  pd 3 (aHn α β (xx i))=aGg α^4*aHn α β (pd 0 (xx i)):=by
 fin_cases i<;>simp[aHp,aGe,aGg,pderiv_X,f44]<;>ring
theorem f43(P:ahI k):
  pd 3 (aHn α β P)=aGg α^4*aHn α β (pd 0 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,uFG]
  ring
end Triple
end aaa.adI
end
end TripleChain
section TripleCrest
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
/-- This linear combination uses all third derivatives of jet weight six. -/
def crest(H:ahI k):ahI k:=
 -(8*pd 2 (pd 2 (pd 2 H))+72*pd 1 (pd 2 (pd 3 H))+108*pd 0 (pd 3 (pd 3 H)))
theorem uFC(hw:Raw.index H≤6):
  aGg α^2*aHn α β (crest H) =
  aGg α^2*pd 1 (pd 1 (pd 1 (aHn α β H)))
  + 6*aGg α^2*pd 0 (pd 1 (pd 2 (aHn α β H)))
  - 6*aGg α*pd 1 (pd 1 (pd 2 (aHn α β H)))
  - 6*aGg α*pd 0 (pd 2 (pd 2 (aHn α β H)))
  - 6*aGg α*pd 0 (pd 1 (pd 3 (aHn α β H)))
  + 3*pd 1 (pd 2 (pd 2 (aHn α β H)))
  + 3*pd 1 (pd 1 (pd 3 (aHn α β H)))
  + 6*pd 0 (pd 2 (pd 3 (aHn α β H)))
  - aGg α^8*aHn α β (pd 0 (pd 0 (pd 0 H))):=by
 have h1:=uEI 1 3 3 hw (by decide)
 have h2:=uEI 2 2 3 hw (by decide)
 have h3:=uEI 2 3 3 hw (by decide)
 simp only[crest,map_neg,map_add,map_mul,map_ofNat,f40,f41,f42,f43,pderiv_mul,
  f44,lp,l1,zero_mul,add_zero,zero_add,pderiv_comm,h1,h2,h3,map_zero]
 ring1
theorem nz7(hw:Raw.index H≤6)(h:aGg α^m∣aHn α β H):
  aGg α^(min m 8-2)∣aHn α β (crest H):=by
 refine aHI (m:=min m 8) (w:=2) ?_
 rw[uFC hw]
 have h':=dvd_trans (pow_dvd_pow (aGg α) (min_le_left m 8)) h
 have hz (i j l:Coord):aGg α^(min m 8)∣pd i (pd j (pd l (aHn α β H))):=
  aJE _ (aJE _ (aJE _ h'))
 have ht (a b c:Coord) (s:ahI k):
   aGg α^(min m 8)∣s*pd a (pd b (pd c (aHn α β H))):=
  dvd_mul_of_dvd_right (hz _ _ _) _
 have hs (a b c:Coord) (s t:ahI k):
   aGg α^(min m 8)∣s*t*pd a (pd b (pd c (aHn α β H))):=ht _ _ _ _
 exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_add
  (ht 1 1 1 _) (hs 0 1 2 _ _)) (hs 1 1 2 _ _)) (hs 0 2 2 _ _)) (hs 0 1 3 _ _))
  (ht 1 2 2 _)) (ht 1 1 3 _)) (ht 0 2 3 _))
  (dvd_trans (pow_dvd_pow (aGg α) (min_le_right m 8)) (dvd_mul_right ..))
end Triple
end aaa.adI
end
end TripleCrest
end
section
section TripleRise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def iter(i:Coord)(n:ℕ)(H:ahI k):ahI k:=(pd i)^[n] H
@[simp] theorem kSm (i:Coord) (H:ahI k):iter i 0 H=H:=rfl
theorem kSk(i:Coord)(n:ℕ)(H:ahI k):
  iter i (n+1) H=iter i n (pd i H):=by rw[iter,Function.iterate_succ_apply];rfl
theorem nzd(i:Coord)(n:ℕ)(H:ahI k):
  iter i (n+1) H=pd i (iter i n H):=by rw[iter,Function.iterate_succ_apply'];rfl
theorem khN(i j:Coord)(n:ℕ)(H:ahI k):
  iter i n (pd j H)=pd j (iter i n H):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[nzd,ih,pderiv_comm i j,nzd]
theorem nzg(i:Coord)(n:ℕ)(F G:ahI k):
  iter i n (F+G)=iter i n F+iter i n G:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[nzd,ih,map_add,nzd,nzd]
theorem uFI(i:Coord)(n:ℕ)(x:Polynomial k)(F:ahI k):
  iter i n (cc x*F)=cc x*iter i n F:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[nzd,ih,pderiv_C_mul,nzd]
theorem nzc(n:ℕ)(H:ahI k):
  iter 0 (n+1) (aHn α β H) =
   aGg α*iter 0 n (aHn α β (pd 0 H))+iter 0 n (aHn α β (pd 1 H)):=by
 rw[kSk,f40,pow_one,nzg,aGg,uFI]
theorem nzb(i:Coord)(n:ℕ)(h:aGg α^m∣F):aGg α^m∣iter i n F:=by
 induction n with
 | zero=>exact h
 | succ n ih=>rw[nzd];exact aJE i ih
theorem f4Z(i:Coord)(ho:Raw.index H≤r):Raw.index (pd i H)≤r-i.val:=
 (weightedTotalDegree_pderiv_le_sub Fin.val i H).trans (Nat.sub_le_sub_right ho _)
theorem arh(n r:ℕ)(H:ahI k)(ho:Raw.index H≤r):
  ∃B:ahI k,aGg α^r*iter 0 n (aHn α β H) =
   aGg α^n*((n.choose r:ahI k)*aHn α β (iter 0 (n-r) (iter 1 r H))+aGg α*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp⟩
  | succ r=>exact⟨aGg α^r*aHn α β H,by simp[pow_succ'];ring⟩
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=f4Z 0 ho
  rw[nzc]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho Dp)
   obtain⟨B,hB⟩:=ih 0 _ h0
   have he:iter 0 n (0:ahI k)=0:=by
    clear ih hB
    induction n with
    | zero=>rfl
    | succ n ih=>rw[nzd,ih,map_zero]
   refine⟨B,?_⟩
   simp only[h1,map_zero,he,Nat.choose_zero_right,Nat.cast_one,kSm,Nat.sub_zero,pow_zero,
    one_mul,add_zero] at hB ⊢
   rw[hB,kSk,pow_succ']
   ring
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(f4Z 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show aGg α^(r+1)*(aGg α*iter 0 n (aHn α β (pd 0 H))) =
    aGg α*(aGg α^(r+1)*iter 0 n (aHn α β (pd 0 H))) by ring,
    hB,pow_succ' (aGg α) r,mul_assoc,hC,
    Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,kSk 1 r H]
   rw[khN 1 0 (r+1) H,kSk 1 r H,←kSk 0]
   by_cases hl:r<n
   · rw[show n-(r+1)+1=n-r by omega,pow_succ' (aGg α) n]
     ring
   rw[Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero,pow_succ' (aGg α) n]
   ring
end Triple
end aaa.adI
end
end TripleRise
section QuadHead
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem rLv(i j q z:Coord)(hw:Raw.index H≤6)
  (hp:6< i.val+j.val+q.val+z.val)(hl:0< i.val):
  pd i (pd j (pd q (pd z H)))=0:=by
 apply gone
 have h:=f4Z j (f4Z q (f4Z z hw))
 exact h.trans_lt (by omega)
def aum(H:ahI k):ahI k:=
  24*pd 1 (pd 1 (pd 2 (pd 2 (H)))) +
  32*pd 0 (pd 2 (pd 2 (pd 2 (H)))) +
  24*pd 1 (pd 1 (pd 1 (pd 3 (H)))) +
  288*pd 0 (pd 1 (pd 2 (pd 3 (H)))) +
  216*pd 0 (pd 0 (pd 3 (pd 3 (H))))
theorem uFO(hw:Raw.index H≤6):
  aGg α^3*aHn α β (aum H) =
  6*aGg α^3*pd 0 (pd 0 (pd 1 (pd 1 (aHn α β H))))
  + 4*aGg α^3*pd 0 (pd 0 (pd 0 (pd 2 (aHn α β H))))
  - 12*aGg α^2*pd 0 (pd 1 (pd 1 (pd 1 (aHn α β H))))
  - 36*aGg α^2*pd 0 (pd 0 (pd 1 (pd 2 (aHn α β H))))
  - 4*aGg α^2*pd 0 (pd 0 (pd 0 (pd 3 (aHn α β H))))
  + 3*aGg α*pd 1 (pd 1 (pd 1 (pd 1 (aHn α β H))))
  + 36*aGg α*pd 0 (pd 1 (pd 1 (pd 2 (aHn α β H))))
  + 18*aGg α*pd 0 (pd 0 (pd 2 (pd 2 (aHn α β H))))
  + 24*aGg α*pd 0 (pd 0 (pd 1 (pd 3 (aHn α β H))))
  - 4*pd 1 (pd 1 (pd 1 (pd 2 (aHn α β H))))
  - 12*pd 0 (pd 1 (pd 2 (pd 2 (aHn α β H))))
  - 12*pd 0 (pd 1 (pd 1 (pd 3 (aHn α β H))))
  - 12*pd 0 (pd 0 (pd 2 (pd 3 (aHn α β H))))
  + aGg α^9*aHn α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))):=by
 have z0133:=uEI 1 3 3 hw Dp
 have z0223:=uEI 2 2 3 hw Dp
 have z0233:=uEI 2 3 3 hw Dp
 have z1123:=rLv 1 1 2 3 hw Dp Dp
 have z1133:=rLv 1 1 3 3 hw Dp Dp
 have z1222:=rLv 1 2 2 2 hw Dp Dp
 have z1223:=rLv 1 2 2 3 hw Dp Dp
 have z1233:=rLv 1 2 3 3 hw Dp Dp
 have z2222:=rLv 2 2 2 2 hw Dp Dp
 have z2223:=rLv 2 2 2 3 hw Dp Dp
 simp only[aum,map_neg,map_add,map_mul,map_ofNat,f40,f41,f42,f43,pderiv_mul,
  f44,lp,l1,zero_mul,add_zero,zero_add,pderiv_comm,map_zero,z0133,z0223,z0233,z1123,z1133,z1222,z1223,z1233,z2222,z2223]
 ring1
theorem uFN(hw:Raw.index H≤6)(h:aGg α^m∣aHn α β H):
  aGg α^(min m 9-3)∣aHn α β (aum H):=by
 refine aHI (m:=min m 9) (w:=3) ?_
 rw[uFO hw]
 have h':=dvd_trans (pow_dvd_pow (aGg α) (min_le_left m 9)) h
 have ht (i j l o:Coord) (s:ahI k):
   aGg α^(min m 9)∣s*pd i (pd j (pd l (pd o (aHn α β H)))):=
  dvd_mul_of_dvd_right (aJE _ (aJE _ (aJE _ (aJE _ h')))) _
 exact dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_add (ht 0 0 1 1 _) (ht 0 0 0 2 _)) (ht 0 1 1 1 _)) (ht 0 0 1 2 _)) (ht 0 0 0 3 _)) (ht 1 1 1 1 _)) (ht 0 1 1 2 _)) (ht 0 0 2 2 _)) (ht 0 0 1 3 _)) (ht 1 1 1 2 _)) (ht 0 1 2 2 _)) (ht 0 1 1 3 _)) (ht 0 0 2 3 _))
  (dvd_trans (pow_dvd_pow (aGg α) (min_le_right m 9)) (dvd_mul_right ..))
end Triple
end aaa.adI
end
end QuadHead
end
section
section TriplePeak
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
/-- Leading coefficients of the repeated horizontal derivatives vanish. -/
def dWq(α β:k)(F:ahI k)(r N:ℕ):=
 ∀n≤N,aGg α^(n+1)∣aGg α^r*iter 0 n (aHn α β F)
theorem rLg(h:aGg α^m∣F)(hl:n< m+r):
  aGg α^(n+1)∣aGg α^r*iter 0 n F:=by
 apply dvd_trans (pow_dvd_pow (aGg α) (show n+1≤r+m by omega))
 rw[pow_add]
 exact mul_dvd_mul (dvd_refl _) (nzb _ _ h)
theorem ready(h:aGg α^m∣aHn α β H)(hl:n< m+r):dWq α β H r n:=
 fun _ hi=>rLg h (lt_of_le_of_lt hi hl)
variable[CharP k 2130706433]
theorem f45(hp:0<n)(hc:n<2130706433):IsUnit (n:ahI k):=by
 have hh:(n:k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 n).not.mpr
  (Nat.not_dvd_of_pos_of_lt hp hc)
 simpa only[map_natCast] using (isUnit_iff_ne_zero.mpr hh).map ((cc).comp Polynomial.C)
theorem f46(hu:IsUnit F)(h:H∣F*G):H∣G:=by
 obtain⟨q,hq⟩:=hu.exists_left_inv
 have ht:=dvd_mul_of_dvd_right h q
 rwa[←mul_assoc,hq,one_mul] at ht
theorem dOO(hr:Raw.index H≤r)(hn:n≤14)(hi:r≤n):
  aGg α^(n+1)∣aGg α^r*iter 0 n (aHn α β H)↔
  aGg α∣aHn α β (iter 0 (n-r) (iter 1 r H)):=by
 obtain⟨B,hB⟩:=arh (α:=α) (β:=β) n r H hr
 rw[hB,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (aGh _))]
 have hh:IsUnit (n.choose r:ahI k):=
  f45 (Nat.choose_pos hi) ((Nat.choose_le_two_pow n r).trans_lt
   ((Nat.pow_le_pow_right Dp hn).trans_lt Dp))
 constructor
 · intro h
   exact f46 hh ((dvd_add_left (dvd_mul_right _ B)).mp h)
 · intro h
   exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)
theorem dWq.down(hh:dWq α β H r (n+1))(hr:Raw.index H≤r)(hn:n+1≤14):
  dWq α β (pd 0 H) r n:=by
 intro a ha
 by_cases h:r≤a
 · have hx:Raw.index (pd 0 H)≤r:=f4Z 0 hr
   apply(dOO hx (by omega) h).mpr
   have h₀:=(dOO hr (show a+1≤14 by omega) (show r≤a+1 by omega)).mp
    (hh (a+1) (by omega))
   rw[show a+1-r=a-r+1 by omega,kSk] at h₀
   rwa[khN]
 exact dvd_trans (pow_dvd_pow _ (show a+1≤r by omega)) (dvd_mul_right ..)
theorem dWq.smaller(hh:dWq α β H r n)(hl:m≤n):dWq α β H r m:=
 fun a ha=>hh a (ha.trans hl)
end Triple
end aaa.adI
end
end TriplePeak
section TripleBack
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def nyM(α:k)(F:ahI k)(r n:ℕ):=
 ∀a≤n,aGg α^(a+1)∣aGg α^r*iter 0 a F
variable[CharP k 2130706433]
theorem nyM.trim{u:Polynomial k}(hu:IsUnit (cc u))
  (h:nyM α (aGg α^q*F+cc u*G) r n)
  (hf:nyM α F (r+q) n):nyM α G r n:=by
 intro a ha
 have h₀:=h a ha
 rw[nzg,uFI,show aGg α^q=cc ((aGn α)^q) by rw[aGg,map_pow],
  uFI,map_pow,←aGg,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc u)] at h₀
 exact f46 hu ((dvd_add_right (hf a ha)).mp h₀)
theorem rK9(h:nyM α (pd 1 (aHn α β (H))) r n)
  (h₀:nyM α (aHn α β (pd 0 (H))) (r+2) n):
  nyM α (aHn α β (pd 2 (H))) r n:=by
 have hu:IsUnit (cc (-2)):=by
  rw[map_neg,map_ofNat]
  exact(show IsUnit (2:ahI k) from by simpa using f45 (k:=k) (n:=2) Dp Dp).neg
 refine nyM.trim hu ?_ h₀
 rw[show aGg α^2*(aHn α β (pd 0 (H)))+cc (-2)*(aHn α β (pd 2 (H))) =
    pd 1 (aHn α β (H)) by
  simp only[f41,map_neg,map_ofNat,pderiv_mul,map_add,f44,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem rLa(h:nyM α (pd 1 (pd 1 (aHn α β (H)))) r n)
  (h₀:nyM α (pd 1 (aHn α β (pd 0 (H)))) (r+2) n):
  nyM α (pd 1 (aHn α β (pd 2 (H)))) r n:=by
 have hu:IsUnit (cc (-2)):=by
  rw[map_neg,map_ofNat]
  exact(show IsUnit (2:ahI k) from by simpa using f45 (k:=k) (n:=2) Dp Dp).neg
 refine nyM.trim hu ?_ h₀
 rw[show aGg α^2*(pd 1 (aHn α β (pd 0 (H))))+cc (-2)*(pd 1 (aHn α β (pd 2 (H)))) =
    pd 1 (pd 1 (aHn α β (H))) by
  simp only[f41,map_neg,map_ofNat,pderiv_mul,map_add,f44,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem uFK(h:nyM α (pd 1 (pd 1 (pd 1 (aHn α β (H))))) r n)
  (h₀:nyM α (pd 1 (pd 1 (aHn α β (pd 0 (H))))) (r+2) n):
  nyM α (pd 1 (pd 1 (aHn α β (pd 2 (H))))) r n:=by
 have hu:IsUnit (cc (-2)):=by
  rw[map_neg,map_ofNat]
  exact(show IsUnit (2:ahI k) from by simpa using f45 (k:=k) (n:=2) Dp Dp).neg
 refine nyM.trim hu ?_ h₀
 rw[show aGg α^2*(pd 1 (pd 1 (aHn α β (pd 0 (H)))))+cc (-2)*(pd 1 (pd 1 (aHn α β (pd 2 (H))))) =
    pd 1 (pd 1 (pd 1 (aHn α β (H)))) by
  simp only[f41,map_neg,map_ofNat,pderiv_mul,map_add,f44,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem nyV(h:nyM α (pd 2 (aHn α β (H))) r n)
  (h₀:nyM α (aHn α β (pd 0 (H))) (r+3) n):
  nyM α (aHn α β (pd 3 (H))) r n:=by
 have hu:IsUnit (cc (6)):=by
  rw[map_ofNat]
  exact aI7 (cc)
 refine nyM.trim hu ?_ h₀
 rw[show aGg α^3*(aHn α β (pd 0 (H)))+cc (6)*(aHn α β (pd 3 (H))) =
    pd 2 (aHn α β (H)) by
  simp only[f42,map_ofNat,pderiv_mul,map_add,f44,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem uFL(h:nyM α (pd 1 (pd 2 (aHn α β (H)))) r n)
  (h₀:nyM α (pd 1 (aHn α β (pd 0 (H)))) (r+3) n):
  nyM α (pd 1 (aHn α β (pd 3 (H)))) r n:=by
 have hu:IsUnit (cc (6)):=by
  rw[map_ofNat]
  exact aI7 (cc)
 refine nyM.trim hu ?_ h₀
 rw[show aGg α^3*(pd 1 (aHn α β (pd 0 (H))))+cc (6)*(pd 1 (aHn α β (pd 3 (H)))) =
    pd 1 (pd 2 (aHn α β (H))) by
  simp only[f42,map_ofNat,pderiv_mul,map_add,f44,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
end Triple
end aaa.adI
end
end TripleBack
section TripleEdge
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem front(h:aGg α^m∣F)(hl:n< m+r):nyM α F r n:=
 fun _ hi=>rLg h (lt_of_le_of_lt hi hl)
theorem nyM.join{v:Polynomial k}
  (hf:nyM α F (r+q) n)(hg:nyM α G r n):
  nyM α (aGg α^q*F+cc v*G) r n:=by
 intro a ha
 rw[nzg,uFI,show aGg α^q=cc ((aGn α)^q) by rw[aGg,map_pow],
  uFI,map_pow,←aGg,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc v)]
 exact dvd_add (hf a ha) (dvd_mul_of_dvd_right (hg a ha) (cc v))
theorem rLj(h₀:nyM α (aHn α β (pd 0 H)) (r+2) n)
  (h₂:nyM α (aHn α β (pd 2 H)) r n):
  nyM α (pd 1 (aHn α β H)) r n:=by
 simpa only[f41,map_neg,map_ofNat] using nyM.join (v:= -2) h₀ h₂
theorem uFM(h₀:nyM α (pd 1 (aHn α β (pd 0 H))) (r+2) n)
  (h₂:nyM α (pd 1 (aHn α β (pd 2 H))) r n):
  nyM α (pd 1 (pd 1 (aHn α β H))) r n:=by
 simpa only[f41,map_neg,map_ofNat,pderiv_mul,map_add,f44,lp,neg_zero,zero_mul,zero_add]
  using nyM.join (v:= -2) h₀ h₂
theorem edge(h:aGg α^m∣aHn α β H)(hm:n+1≤ m)(hn:n+3≤14)
  (ho:Raw.index H≤6):
  dWq α β (pd 2 (pd 2 (pd 2 H))) 0 n ∧
  dWq α β (pd 2 (pd 3 H)) 1 (n+1):=by
 have s111_:nyM α (pd 1 (pd 1 (pd 1 (aHn α β (H))))) 0 n:=front (r:=0) (n:=n) (aJE 1 (aJE 1 (aJE 1 h))) (by omega)
 have s_:dWq α β (H) 6 (n+3):=front (r:=6) (n:=(n+3)) h (by omega)
 have s_0:dWq α β (pd 0 (H)) 6 (n+2):=dWq.down (n:=(n+2)) (r:=6) s_ ho (by omega)
 have s_00:dWq α β (pd 0 (pd 0 (H))) 6 (n+1):=dWq.down (n:=(n+1)) (r:=6) s_0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6)) (by omega)
 have s_000:dWq α β (pd 0 (pd 0 (pd 0 (H)))) 6 n:=dWq.down (n:=n) (r:=6) s_00 ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6)) (by omega)
 have s1_:nyM α (pd 1 (aHn α β (H))) 4 (n+2):=front (r:=4) (n:=(n+2)) (aJE 1 h) (by omega)
 have s_2:dWq α β (pd 2 (H)) 4 (n+2):=rK9 (r:=4) (n:=(n+2)) s1_ s_0
 have s_02:dWq α β (pd 0 (pd 2 (H))) 4 (n+1):=dWq.down (n:=(n+1)) (r:=4) s_2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4)) (by omega)
 have s_20:dWq α β (pd 2 (pd 0 (H))) 4 (n+1):=by rw[pderiv_comm 2 0 (H)];exact s_02
 have s_020:dWq α β (pd 0 (pd 2 (pd 0 (H)))) 4 n:=dWq.down (n:=n) (r:=4) s_20 ((f4Z 2 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(2:Coord).val≤4)) (by omega)
 have s_200:dWq α β (pd 2 (pd 0 (pd 0 (H)))) 4 n:=by rw[pderiv_comm 2 0 (pd 0 (H))];exact s_020
 have s1_00:nyM α (pd 1 (aHn α β (pd 0 (pd 0 (H))))) 4 n:=rLj (r:=4) (n:=n) s_000 s_200
 have s_002:dWq α β (pd 0 (pd 0 (pd 2 (H)))) 4 n:=dWq.down (n:=n) (r:=4) s_02 ((f4Z 0 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4)) (by omega)
 have s11_:nyM α (pd 1 (pd 1 (aHn α β (H)))) 2 (n+1):=front (r:=2) (n:=(n+1)) (aJE 1 (aJE 1 h)) (by omega)
 have s1_0:nyM α (pd 1 (aHn α β (pd 0 (H)))) 4 (n+1):=rLj (r:=4) (n:=(n+1)) s_00 s_20
 have s1_2:nyM α (pd 1 (aHn α β (pd 2 (H)))) 2 (n+1):=rLa (r:=2) (n:=(n+1)) s11_ s1_0
 have s_22:dWq α β (pd 2 (pd 2 (H))) 2 (n+1):=rK9 (r:=2) (n:=(n+1)) s1_2 s_02
 have s_022:dWq α β (pd 0 (pd 2 (pd 2 (H)))) 2 n:=dWq.down (n:=n) (r:=2) s_22 ((f4Z 2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2)) (by omega)
 have s_202:dWq α β (pd 2 (pd 0 (pd 2 (H)))) 2 n:=by rw[pderiv_comm 2 0 (pd 2 (H))];exact s_022
 have s1_02:nyM α (pd 1 (aHn α β (pd 0 (pd 2 (H))))) 2 n:=rLj (r:=2) (n:=n) s_002 s_202
 have s1_20:nyM α (pd 1 (aHn α β (pd 2 (pd 0 (H))))) 2 n:=by rw[pderiv_comm 2 0 (H)];exact s1_02
 have s11_0:nyM α (pd 1 (pd 1 (aHn α β (pd 0 (H))))) 2 n:=uFM (r:=2) (n:=n) s1_00 s1_20
 have s11_2:nyM α (pd 1 (pd 1 (aHn α β (pd 2 (H))))) 0 n:=uFK (r:=0) (n:=n) s111_ s11_0
 have s1_22:nyM α (pd 1 (aHn α β (pd 2 (pd 2 (H))))) 0 n:=rLa (r:=0) (n:=n) s11_2 s1_02
 have s_222:dWq α β (pd 2 (pd 2 (pd 2 (H)))) 0 n:=rK9 (r:=0) (n:=n) s1_22 s_022
 have s12_:nyM α (pd 1 (pd 2 (aHn α β (H)))) 1 (n+1):=front (r:=1) (n:=(n+1)) (aJE 1 (aJE 2 h)) (by omega)
 have s1_3:nyM α (pd 1 (aHn α β (pd 3 (H)))) 1 (n+1):=uFL (r:=1) (n:=(n+1)) s12_ s1_0
 have s2_:nyM α (pd 2 (aHn α β (H))) 3 (n+2):=front (r:=3) (n:=(n+2)) (aJE 2 h) (by omega)
 have s_3:dWq α β (pd 3 (H)) 3 (n+2):=nyV (r:=3) (n:=(n+2)) s2_ s_0
 have s_03:dWq α β (pd 0 (pd 3 (H))) 3 (n+1):=dWq.down (n:=(n+1)) (r:=3) s_3 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3)) (by omega)
 have s_23:dWq α β (pd 2 (pd 3 (H))) 1 (n+1):=rK9 (r:=1) (n:=(n+1)) s1_3 s_03
 exact⟨s_222,s_23⟩
end Triple
end aaa.adI
end
end TripleEdge
end
section
section TripleKill
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem nAU(h:aGg α^m∣aHn α β H)(hm:n+1≤ m)(hn:n+3≤14)
  (ho:Raw.index H≤6)(hz:crest H=0):
  aGg α∣aHn α β (iter 0 (n+1) (pd 3 (pd 3 H))):=by
 obtain⟨ha,hb⟩:=edge h hm hn ho
 have h₂:Raw.index (pd 2 H)≤4:=f4Z 2 ho
 have h₂₂:Raw.index (pd 2 (pd 2 H))≤2:=f4Z 2 h₂
 have h₂₂₂:Raw.index (pd 2 (pd 2 (pd 2 H)))≤0:=f4Z 2 h₂₂
 have h₃:Raw.index (pd 3 H)≤3:=f4Z 3 ho
 have h₂₃:Raw.index (pd 2 (pd 3 H))≤1:=f4Z 2 h₃
 have ea:aGg α∣aHn α β (iter 0 n (pd 2 (pd 2 (pd 2 H)))):=by
  simpa only[Nat.sub_zero,kSm] using
   (dOO h₂₂₂ (show n≤14 by omega) (Nat.zero_le n)).mp (ha n le_rfl)
 have eb:aGg α∣aHn α β (iter 0 n (pd 1 (pd 2 (pd 3 H)))):=by
  have he:=(dOO h₂₃ (show n+1≤14 by omega) (show 1≤n+1 by omega)).mp (hb _ le_rfl)
  rw[Nat.add_sub_cancel] at he
  exact he
 rw[crest,neg_eq_zero] at hz
 have eq:=congrArg (fun P:ahI k=>aHn α β (iter 0 n P)) hz
 have hf (p:ℕ) (F:ahI k):iter 0 n ((p:ahI k)*F)=(p:ahI k)*iter 0 n F:=by
  simpa only[map_natCast] using uFI 0 n (p:Polynomial k) F
 have hzero:iter 0 n (0:ahI k)=0:=by
  simpa only[Nat.cast_zero,zero_mul] using hf 0 H
 rw[nzg,nzg,←Nat.cast_ofNat (n:=8),←Nat.cast_ofNat (n:=72),
  ←Nat.cast_ofNat (n:=108),hf,hf,hf,hzero,map_add,map_add,map_mul,map_mul,map_mul,
  map_natCast,map_natCast,map_natCast,map_zero] at eq
 rw[kSk]
 apply f46 (f45 (n:=108) (by decide) (by decide))
 rw[eq_neg_of_add_eq_zero_right eq]
 exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right eb _))
theorem uFJ(h:aGg α^m∣aHn α β H)(hm:n≤m)(hm₃:3≤m)
  (hn:n+2≤14)(ho:Raw.index H≤6)(hz:crest H=0):
  aGg α∣aHn α β (iter 0 n (pd 3 (pd 3 H))):=by
 cases n with
 | zero=>
  rw[kSm]
  exact dvd_trans (dvd_pow_self _ (show m-1-1≠0 by omega)) (abG (abG h))
 | succ n=>exact nAU h hm hn ho hz
end Triple
end aaa.adI
end
end TripleKill
section TripleLift
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem hNs(i:Coord)(h:F.totalDegree≤n):
  (pd i F).totalDegree≤n-1:=by
 rw[←weightedTotalDegree_one] at h ⊢
 exact(weightedTotalDegree_pderiv_le_sub 1 i F).trans (Nat.sub_le_sub_right h 1)
theorem uFH(hr:Raw.index F≤0)(hd:F.totalDegree≤14)
  (hp:aGg α^m∣pd 0 F):
  aGg α^m∣F-cc (F.coeff 0):=by
 apply aIm.mpr
 intro x
 rw[coeff_sub]
 by_cases hx:x=0
 · simp[hx]
 rw[coeff_C,if_neg (Ne.symm hx),sub_zero]
 by_cases he:x∈F.support
 · have hw:adI.ord x≤0:=le_trans (Finset.le_sup (f:=Finsupp.weight Fin.val) he) hr
   rw[adI.ad8] at hw
   have h₀:0<x 0:=by
    by_contra h
    apply hx
    ext i
    fin_cases i<;>simp<;>omega
   have hm:=(le_degreeOf_of_mem_support 0 he).trans ((degreeOf_le_totalDegree F 0).trans hd)
   obtain⟨y,rfl⟩:=aoo h₀
   simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hm
   have hu:IsUnit ((y 0:Polynomial k)+1):=by
    have hh:((y 0+1:ℕ):k)≠0:=
     (CharP.cast_eq_zero_iff k 2130706433 (y 0+1)).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa only[map_natCast,Nat.cast_add_one,map_add,map_one] using (isUnit_iff_ne_zero.mpr hh).map Polynomial.C
   have hdv:=aIm.mp hp y
   rw[coeff_pderiv] at hdv
   obtain⟨a,ha⟩:=hu.exists_right_inv
   have ht:=dvd_mul_of_dvd_left hdv a
   rwa[mul_assoc,ha,mul_one] at ht
 rw[notMem_support_iff.mp he]
 exact dvd_zero _
theorem kSn(hr:Raw.index F≤0)(hd:F.totalDegree≤n)(hn:n≤14)
  (hp:∀j≤n,aGg α^m∣aHn α β (iter 0 j F)):aGg α^m∣F:=by
 induction n generalizing F with
 | zero=>
  rw[totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)] at hp ⊢
  have hv:=hp 0 (Nat.zero_le _)
  rw[kSm,algHom_C,algebraMap_eq] at hv
  exact hv
 | succ n ih=>
  have hp' (j:ℕ) (hj:j≤n):aGg α^m∣aHn α β (iter 0 j (pd 0 F)):=by
   rw[←kSk]
   exact hp (j+1) (by omega)
  have hr':Raw.index (pd 0 F)≤0:=f4Z 0 hr
  have hd':(pd 0 F).totalDegree≤n:=hNs 0 hd
  have ht:=ih hr' hd' (by omega) hp'
  have hu:=uFH hr (hd.trans hn) ht
  have hv:=aHK (aHn α β) hu
  rw[map_sub,algHom_C,algebraMap_eq] at hv
  have hc:=(dvd_sub_right (hp 0 (Nat.zero_le _))).mp hv
  exact(dvd_sub_left hc).mp hu
theorem nCt(h:aGg α^m∣aHn α β H)(hm:n≤m)(hm₃:3≤m)
  (hn:n+2≤14)(ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤n):
  aGg α∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 rw[←pow_one (aGg α)]
 apply kSn (β:=β) hr hd (by omega)
 intro j hj
 rw[pow_one]
 exact uFJ h (hj.trans hm) hm₃ (by omega) ho hz
end Triple
end aaa.adI
end
end TripleLift
end
section
section TripleTwice
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def term(α β:k)(H:ahI k)(n r:ℕ):=
 (n.choose r:ahI k)*aHn α β (iter 0 (n-r) (iter 1 r H))
def pair(α β:k)(H:ahI k)(n:ℕ):ℕ→ahI k
 | 0=>term α β H n 0
 | r+1=>term α β H n (r+1)+aGg α*term α β H n r
theorem nzQ:
  term α β (pd 0 H) n 0=term α β H (n+1) 0:=by
 simp only[term,Nat.sub_zero,kSm,Nat.choose_zero_right,kSk 0 n H]
theorem k0B:
  term α β (pd 0 H) n (r+1)+term α β (pd 1 H) n r =
   term α β H (n+1) (r+1):=by
 rw[term,term,term,khN 1 0,←kSk 0,←kSk 1 r H,
  Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
 by_cases hl:r<n
 · rw[show n-(r+1)+1=n-r by omega]
   ring
 rw[Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero]
 ring
theorem uFR:
  pair α β (pd 0 H) n (r+1)+pair α β (pd 1 H) n r =
   pair α β H (n+1) (r+1):=by
 cases r with
 | zero=>rw[pair,pair,pair,←k0B,nzQ];ring
 | succ r=>
  rw[pair,pair,pair,←k0B,←k0B]
  ring
theorem nAw(n:ℕ):iter 0 n (0:ahI k)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[nzd,ih,map_zero]
theorem twice(n r:ℕ)(H:ahI k)(ho:Raw.index H≤r):
  ∃B:ahI k,aGg α^r*iter 0 n (aHn α β H) =
   aGg α^n*(pair α β H n r+aGg α^2*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[pair,term]⟩
  | succ r=>
   cases r with
   | zero=>exact⟨0,by simp[pair,term]⟩
   | succ r=>
    refine⟨aGg α^r*aHn α β H,?_⟩
    simp[pair,term,Nat.choose_eq_zero_of_lt,pow_succ]
    ring
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=f4Z 0 ho
  rw[nzc]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho Dp)
   obtain⟨B,hB⟩:=ih 0 _ h0
   refine⟨B,?_⟩
   simp only[h1,map_zero,nAw,pow_zero,one_mul,add_zero,pair,nzQ] at hB ⊢
   rw[hB,pow_succ' (aGg α) n,mul_assoc]
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(f4Z 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show aGg α^(r+1)*(aGg α*iter 0 n (aHn α β (pd 0 H))) =
    aGg α*(aGg α^(r+1)*iter 0 n (aHn α β (pd 0 H))) by ring,
    hB,pow_succ' (aGg α) r,mul_assoc,hC,←uFR,pow_succ' (aGg α) n]
   ring
end Triple
end aaa.adI
end
end TripleTwice
section TripleMatrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem nzi(i:Coord)(j s:ℕ) [s.AtLeastTwo](P:ahI k):
  iter i j (ofNat(s)*P)= ofNat(s)*iter i j P:=by
 rw[←map_ofNat cc,uFI]
theorem rLh(i:Coord)(j:ℕ)(P:ahI k):
  iter i j (-P)= -iter i j P:=by
 induction j with
 | zero=>rfl
 | succ j ih=>rw[nzd,ih,map_neg,nzd]
theorem nzh(i:Coord)(j s:ℕ)(P:ahI k):
  iter i j (aGg α^s*P)=aGg α^s*iter i j P:=by
 rw[aGg,←map_pow,uFI]
theorem nze(i:Coord)(j:ℕ)(P:ahI k):
  iter i j ((-2)*P)=(-2)*iter i j P:=by
 simpa only[map_neg,map_ofNat] using uFI i j (-2:Polynomial k) P
theorem nzL:pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm ..
theorem rLr:pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm ..
theorem rLs:pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm ..
theorem rLb(h:aGg α^(n+2)∣F)
  (e:F=aGg α^n*(G+aGg α^2*H)):aGg α^2∣G:=by
 rw[e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (aGh _))] at h
 exact(dvd_add_left (dvd_mul_right _ _)).mp h
theorem nzJ(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+0+2≤6+m):aGg α^2 ∣
   1*pair α β (H) n 6:=by
 have hd:aGg α^(n+0+2)∣aGg α^6*iter 0 n (aHn α β H):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ h)
 obtain⟨b,e⟩:=twice (α:=α) (β:=β) n 6 (H) ho
 apply rLb (H:=1*b) hd
 linear_combination 1*aGg α^0*e
theorem dGp(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+1+2≤5+m):aGg α^2 ∣
   1*pair α β (pd 0 (H)) n 6+(-2)*pair α β (pd 2 (H)) n 4:=by
 have hd:aGg α^(n+1+2)∣aGg α^5*iter 0 n (pd 1 (aHn α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 1 h))
 obtain⟨b0,e0⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b2,e2⟩:=twice (α:=α) (β:=β) n 4 (pd 2 (H)) ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))
 apply rLb (H:=1*b0+(-2)*b2) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 1]
 linear_combination 1*aGg α^1*e0+(-2)*aGg α^1*e2
theorem dGq(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+1+2≤4+m):aGg α^2 ∣
   1*pair α β (pd 0 (H)) n 6+6*pair α β (pd 3 (H)) n 3:=by
 have hd:aGg α^(n+1+2)∣aGg α^4*iter 0 n (pd 2 (aHn α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 2 h))
 obtain⟨b0,e0⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b3,e3⟩:=twice (α:=α) (β:=β) n 3 (pd 3 (H)) ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))
 apply rLb (H:=1*b0+6*b3) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 1]
 linear_combination 1*aGg α^1*e0+6*aGg α^1*e3
theorem rLl(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+3+2≤3+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6+(-6)*pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4+12*pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2+(-8)*pair α β (pd 2 (pd 2 (pd 2 (H)))) n 0:=by
 have hd:aGg α^(n+3+2)∣aGg α^3*iter 0 n (pd 1 (pd 1 (pd 1 (aHn α β H)))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 1 (aJE 1 (aJE 1 h))))
 obtain⟨b000,e000⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((f4Z 0 ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b002,e002⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((f4Z 0 ((f4Z 0 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b022,e022⟩:=twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((f4Z 0 ((f4Z 2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))
 obtain⟨qXp,e222⟩:=twice (α:=α) (β:=β) n 0 (pd 2 (pd 2 (pd 2 (H)))) ((f4Z 2 ((f4Z 2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(2:Coord).val≤0))
 apply rLb (H:=1*b000+(-6)*b002+12*b022+(-8)*qXp) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 3]
 linear_combination 1*aGg α^3*e000+(-6)*aGg α^3*e002+12*aGg α^3*e022+(-8)*aGg α^3*e222
theorem rLo(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+2+2≤3+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+6*pair α β (pd 0 (pd 3 (H))) n 3+(-2)*pair α β (pd 0 (pd 2 (H))) n 4+(-12)*pair α β (pd 2 (pd 3 (H))) n 1:=by
 have hd:aGg α^(n+2+2)∣aGg α^3*iter 0 n (pd 1 (pd 2 (aHn α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 1 (aJE 2 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b03,e03⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((f4Z 0 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 obtain⟨b02,e02⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((f4Z 0 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b23,e23⟩:=twice (α:=α) (β:=β) n 1 (pd 2 (pd 3 (H))) ((f4Z 2 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(2:Coord).val≤1))
 apply rLb (H:=1*b00+6*b03+(-2)*b02+(-12)*b23) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 2]
 linear_combination 1*aGg α^2*e00+6*aGg α^2*e03+(-2)*aGg α^2*e02+(-12)*aGg α^2*e23
theorem dGr(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+1+2≤3+m):aGg α^2 ∣
   1*pair α β (pd 0 (H)) n 6:=by
 have hd:aGg α^(n+1+2)∣aGg α^3*iter 0 n (pd 3 (aHn α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 3 h))
 obtain⟨b0,e0⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))
 apply rLb (H:=1*b0) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 1]
 linear_combination 1*aGg α^1*e0
theorem rLn(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+3+2≤2+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6+6*pair α β (pd 0 (pd 0 (pd 3 (H)))) n 3+(-4)*pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4+(-24)*pair α β (pd 0 (pd 2 (pd 3 (H)))) n 1+4*pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2:=by
 have hd:aGg α^(n+3+2)∣aGg α^2*iter 0 n (pd 1 (pd 1 (pd 2 (aHn α β H)))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 1 (aJE 1 (aJE 2 h))))
 obtain⟨b000,e000⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((f4Z 0 ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b003,e003⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 0 (pd 3 (H)))) ((f4Z 0 ((f4Z 0 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 obtain⟨b002,e002⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((f4Z 0 ((f4Z 0 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b023,e023⟩:=twice (α:=α) (β:=β) n 1 (pd 0 (pd 2 (pd 3 (H)))) ((f4Z 0 ((f4Z 2 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(2:Coord).val≤1))).trans (by decide:1-(0:Coord).val≤1))
 obtain⟨b022,e022⟩:=twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((f4Z 0 ((f4Z 2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))
 apply rLb (H:=1*b000+6*b003+(-4)*b002+(-24)*b023+4*b022) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 3]
 linear_combination 1*aGg α^3*e000+6*aGg α^3*e003+(-4)*aGg α^3*e002+(-24)*aGg α^3*e023+4*aGg α^3*e022
theorem rLq(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+2+2≤2+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+12*pair α β (pd 0 (pd 3 (H))) n 3+36*pair α β (pd 3 (pd 3 (H))) n 0:=by
 have hd:aGg α^(n+2+2)∣aGg α^2*iter 0 n (pd 2 (pd 2 (aHn α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 2 (aJE 2 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b03,e03⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((f4Z 0 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 obtain⟨b33,e33⟩:=twice (α:=α) (β:=β) n 0 (pd 3 (pd 3 (H))) ((f4Z 3 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(3:Coord).val≤0))
 apply rLb (H:=1*b00+12*b03+36*b33) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 2]
 linear_combination 1*aGg α^2*e00+12*aGg α^2*e03+36*aGg α^2*e33
theorem rLp(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+2+2≤2+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+(-2)*pair α β (pd 0 (pd 2 (H))) n 4:=by
 have hd:aGg α^(n+2+2)∣aGg α^2*iter 0 n (pd 1 (pd 3 (aHn α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 1 (aJE 3 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b02,e02⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((f4Z 0 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 apply rLb (H:=1*b00+(-2)*b02) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 2]
 linear_combination 1*aGg α^2*e00+(-2)*aGg α^2*e02
theorem t6t(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+2+2≤1+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+6*pair α β (pd 0 (pd 3 (H))) n 3:=by
 have hd:aGg α^(n+2+2)∣aGg α^1*iter 0 n (pd 2 (pd 3 (aHn α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 2 (aJE 3 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b03,e03⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((f4Z 0 ((f4Z 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 apply rLb (H:=1*b00+6*b03) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 2]
 linear_combination 1*aGg α^2*e00+6*aGg α^2*e03
end Triple
end aaa.adI
end
end TripleMatrix
end
section
section TripleToll
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem rLi(i:Coord)(F:ahI k):iter i 1 F=pd i F:=rfl
theorem nzU(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:9≤ m)  :
  aGg α^2∣aHn α β (iter 0 6 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=nzJ (n:=8) ho h (by omega)
 obtain⟨b3,e3⟩:=dGr (n:=7) ho h (by omega)
 obtain⟨b22,e22⟩:=rLq (n:=6) ho h (by omega)
 obtain⟨b23,e23⟩:=t6t (n:=6) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,khN 1 0,←kSk 0,Nat.reduceAdd,kSm,
  rLi,show Nat.choose 6 0=1 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
 apply f46 (f45 (n:=1008) (by decide) (by decide))
 rw[Nat.cast_ofNat]
 refine⟨(-3)*b+16*b3+28*b22+(-56)*b23,?_⟩
 linear_combination (-3)*e+16*e3+28*e22+(-56)*e23
theorem uFQ(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:9≤ m)(hz:crest H=0):
  aGg α^2∣aHn α β (iter 0 7 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=nzJ (n:=9) ho h (by omega)
 obtain⟨b1,e1⟩:=dGp (n:=8) ho h (by omega)
 obtain⟨b2,e2⟩:=dGq (n:=8) ho h (by omega)
 obtain⟨q6A,e111⟩:=rLl (n:=6) ho h (by omega)
 obtain⟨b12,e12⟩:=rLo (n:=7) ho h (by omega)
 obtain⟨b3,e3⟩:=dGr (n:=8) ho h (by omega)
 obtain⟨q6B,e112⟩:=rLn (n:=6) ho h (by omega)
 obtain⟨b22,e22⟩:=rLq (n:=7) ho h (by omega)
 obtain⟨b13,e13⟩:=rLp (n:=7) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:ahI k=>aHn α β (iter 0 6 P)) hz
 simp only[nzg,nzi,nAw,map_zero,map_add,map_mul,map_ofNat,←kSk 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,khN 1 0,←kSk 0,Nat.reduceAdd,kSm,
  rLi,show Nat.choose 6 1=6 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 1=7 by decide,
  show Nat.choose 7 2=21 by decide,
  show Nat.choose 7 3=35 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 2=28 by decide,
  show Nat.choose 8 3=56 by decide,
  show Nat.choose 8 4=70 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply f46 (f45 (n:=6480) (by decide) (by decide))
 rw[Nat.cast_ofNat]
 refine⟨20*b+(-90)*b1+(-135)*b2+84*q6A+504*b12+117*b3+(-252)*q6B+(-72)*b22+(-216)*b13,?_⟩
 linear_combination 20*e+(-90)*e1+(-135)*e2+84*e111+504*e12+117*e3+(-252)*e112+(-72)*e22+(-216)*e13+84*ecrest
end Triple
end aaa.adI
end
end TripleToll
section TripleDouble
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem rLu(hr:Raw.index F≤0)
  (h:aGg α^m∣aHn α β F)(hm:n+2≤m):
  aGg α^2∣aHn α β (iter 0 n F):=by
 obtain⟨B,hB⟩:=twice (α:=α) (β:=β) n 0 F hr
 simp only[pow_zero,one_mul,pair,term,Nat.choose_zero_right,Nat.cast_one,
  Nat.sub_zero,kSm] at hB
 exact rLb (dvd_trans (pow_dvd_pow _ hm) (nzb _ _ h)) hB
/-- Double vanishing at every point of order at least nine. -/
theorem uFP(h:aGg α^m∣aHn α β H)(hm:9≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤7):
  aGg α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 refine kSn (β:=β) hr hd (by decide) ?_
 intro j hj
 by_cases hj₁:j=7
 · rw[hj₁]
   exact uFQ ho h hm hz
 by_cases hj₂:j=6
 · rw[hj₂]
   exact nzU ho h hm
 exact rLu hr (abG (abG h)) (by omega)
end Triple
end aaa.adI
end
end TripleDouble
end
section
section TripleCap
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
theorem rNd(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hj:j≤5)(hm:j+5≤ m):
  aGg α^2∣aHn α β (iter 0 j (iter 1 6 H)):=by
 obtain⟨B,hB⟩:=nzJ (n:=j+6) ho h (by omega)
 obtain⟨G,hG⟩:=dGr (n:=j+5) ho h (by omega)
 interval_cases j
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG ⊢
   apply f46 (f45 (n:=1) Dp Dp)
   refine⟨1*B-6*G,?_⟩
   linear_combination 1*hB-6*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply f46 (f45 (n:=7) Dp Dp)
   refine⟨2*B-7*G,?_⟩
   linear_combination 2*hB-7*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply f46 (f45 (n:=28) Dp Dp)
   refine⟨3*B-8*G,?_⟩
   linear_combination 3*hB-8*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply f46 (f45 (n:=84) Dp Dp)
   refine⟨4*B-9*G,?_⟩
   linear_combination 4*hB-9*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply f46 (f45 (n:=42) Dp Dp)
   refine⟨1*B-2*G,?_⟩
   linear_combination 1*hB-2*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,kSm,
    show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply f46 (f45 (n:=462) Dp Dp)
   refine⟨6*B-11*G,?_⟩
   linear_combination 6*hB-11*hG
theorem rM3(ho:Raw.index H≤6)(hs:aTw H≤n+12):
  Raw.index (iter 1 6 H)≤0∧(iter 1 6 H).totalDegree≤n:=by
 have hw (j:ℕ):
   Raw.index (iter 1 j H)≤6-j∧aTw (iter 1 j H)≤n+12-2*j:=by
  induction j with
  | zero=>simpa only[kSm,mul_zero,Nat.sub_zero] using And.intro ho hs
  | succ j ih=>
   rw[nzd]
   have he:=(weightedTotalDegree_pderiv_le_sub slope 1 (iter 1 j H)).trans
    (Nat.sub_le_sub_right ih.2 _)
   rw[show slope 1=2 by decide] at he
   constructor
   · exact(f4Z 1 ih.1).trans (by simp;omega)
   · exact he.trans (by omega)
 exact⟨(hw 6).1,(aTr _).1.trans ((hw 6).2.trans (by omega))⟩
theorem uFB(ho:Raw.index H≤6)(hs:aTw H≤n+12)(hn:n≤5)
  (h:aGg α^m∣aHn α β H)(hm:n+5≤m):aGg α^2∣iter 1 6 H:=by
 obtain⟨hi,hd⟩:=rM3 ho hs
 exact kSn (β:=β) hi hd (by omega)
  (fun j hj=>rNd ho h (by omega) (by omega))
end Triple
end aaa.adI
end
end TripleCap
section TripleGran
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
theorem rMT(i:Coord)(hh:y i+n<2130706433)
  (h:aGn α^m∣(iter i n H).coeff y):
  aGn α^m∣H.coeff (y+Finsupp.single i n):=by
 induction n generalizing H with
 | zero=>simpa only[kSm,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[kSk] at h
  have he:=ih (by omega) h
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,
   ←Finsupp.single_add] at he
  have hu:IsUnit (((y i+n:ℕ):Polynomial k)+1):=by
   have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
   simpa only[map_natCast,Nat.cast_add_one,map_add,map_one] using
    (isUnit_iff_ne_zero.mpr hv).map Polynomial.C
  obtain⟨a,ha⟩:=hu.exists_right_inv
  have ht:=dvd_mul_of_dvd_left he a
  rwa[mul_assoc,ha,mul_one] at ht
theorem uFA(ho:Raw.index H≤6)(hs:aTw H≤n+12)(hn:n≤5)
  (h:aGg α^m∣aHn α β H)(hm:n+5≤m)(hx:x 1=6):
  aGn α^2∣H.coeff x:=by
 have he:=uFB ho hs hn h hm
 have hx':Finsupp.single (1:Coord) 6≤x:=Finsupp.single_le_iff.mpr hx.ge
 let y:=x-Finsupp.single 1 6
 have hy:y+Finsupp.single 1 6=x:=tsub_add_cancel_of_le hx'
 have h₆:y 1+6<2130706433:=by
  have hv:=congrArg (fun z:Shape=>z 1) hy
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
  omega
 exact hy ▸ rMT 1 h₆ (aIm.mp he y)
end Triple
end aaa.adI
end
end TripleGran
section TripleFour
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
open aaa.adH
theorem jYE(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤aTw H)
  (hl:8≤b)(hr:b≤13)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=aTw H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[aei,adW] at hz
 have he':=adW x
 rw[ad8] at hw
 by_cases hdeg:b-1≤x.degree
 · exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (bgz hi hc hp hx ht (by omega:x 0< m) _)
 have hx₁:x 1=6:=by omega
 have ht':aTw H≤(b-8)+12:=by omega
 let v:=fun i=>if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=aLh (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact uFA hu.le ht' (by omega) (hp i).divides (by omega) hx₁
  split
  · rw[pow_one];exact bgG (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.af6 d H x hx
 rw[show b-1=x.degree+1 by omega,mul_add,mul_one]
 omega
end Triple
end aaa.adI
end
end TripleFour
end
section
section SlopeJet
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def rM9(α β:k)(H:ahI k)(n:ℕ):ℕ→ahI k
 | 0=>term α β H n 0
 | 1=>term α β H n 1+aGg α*term α β H n 0
 | r+2=>term α β H n (r+2)+aGg α*term α β H n (r+1)+aGg α^2*term α β H n r
theorem uEG:
  rM9 α β (pd 0 H) n (r+1)+rM9 α β (pd 1 H) n r =
   rM9 α β H (n+1) (r+1):=by
 cases r with
 | zero=>rw[rM9,rM9,rM9,←k0B,nzQ];ring
 | succ r=>
  cases r with
  | zero=>rw[rM9,rM9,rM9,←k0B,←k0B,nzQ];ring
  | succ r=>
   rw[rM9,rM9,rM9,←k0B,←k0B,←k0B]
   ring
theorem uEF(n r:ℕ)(H:ahI k)(ho:Raw.index H≤r):
  ∃B:ahI k,aGg α^r*iter 0 n (aHn α β H) =
   aGg α^n*(rM9 α β H n r+aGg α^3*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[rM9,term]⟩
  | succ r=>
   cases r with
   | zero=>exact⟨0,by simp[rM9,term]⟩
   | succ r=>
    cases r with
    | zero=>exact⟨0,by simp[rM9,term]⟩
    | succ r=>
     refine⟨aGg α^r*aHn α β H,?_⟩
     simp[rM9,term,Nat.choose_eq_zero_of_lt,pow_succ]
     ring
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=f4Z 0 ho
  rw[nzc]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho Dp)
   obtain⟨B,hB⟩:=ih 0 _ h0
   refine⟨B,?_⟩
   simp only[h1,map_zero,nAw,pow_zero,one_mul,add_zero,rM9,nzQ] at hB ⊢
   rw[hB,pow_succ' (aGg α) n,mul_assoc]
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(f4Z 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show aGg α^(r+1)*(aGg α*iter 0 n (aHn α β (pd 0 H))) =
    aGg α*(aGg α^(r+1)*iter 0 n (aHn α β (pd 0 H))) by ring,
    hB,pow_succ' (aGg α) r,mul_assoc,hC,←uEG,pow_succ' (aGg α) n]
   ring
theorem uEH(h:aGg α^(n+3)∣F)
  (e:F=aGg α^n*(G+aGg α^3*H)):aGg α^3∣G:=by
 rw[e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (aGh _))] at h
 exact(dvd_add_left (dvd_mul_right _ _)).mp h
theorem rNg(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+0+3≤6+m):aGg α^3 ∣
   1*rM9 α β (H) n 6:=by
 have hd:aGg α^(n+0+3)∣aGg α^6*iter 0 n (aHn α β H):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ h)
 obtain⟨b,e⟩:=uEF (α:=α) (β:=β) n 6 (H) ho
 apply uEH (H:=1*b) hd
 linear_combination 1*aGg α^0*e
theorem rNf(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+1+3≤3+m):aGg α^3 ∣
   1*rM9 α β (pd 0 (H)) n 6:=by
 have hd:aGg α^(n+1+3)∣aGg α^3*iter 0 n (pd 3 (aHn α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 3 h))
 obtain⟨b0,e0⟩:=uEF (α:=α) (β:=β) n 6 (pd 0 (H)) ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))
 apply uEH (H:=1*b0) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,uEI 2 2 3 ho Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 1]
 linear_combination 1*aGg α^1*e0
end Triple
end aaa.adI
end
end SlopeJet
section SlopeRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
theorem uEy(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:9≤ m)(hz:iter 0 3 (iter 1 6 H)=0):
  aGg α^2∣aHn α β (iter 0 4 (iter 1 5 H)):=by
 obtain⟨B,hB⟩:=rNg (n:=9) ho h (by omega)
 obtain⟨G,hG⟩:=rNf (n:=8) ho h (by omega)
 simp only[rM9,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,
  show Nat.choose 9 6=84 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 4=126 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 4=70 by decide,
  Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
 apply f46 (f45 (n:=126) Dp Dp)
 refine⟨5*B-9*G,?_⟩
 apply mul_left_cancel₀ (aGh α)
 linear_combination 5*hB-9*hG
theorem uEB(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:9≤ m)(hz:iter 0 3 (iter 1 6 H)=0):
  aGg α^2∣aHn α β (iter 0 4 (iter 1 4 (pd 2 H))):=by
 obtain⟨B,hB⟩:=nzJ (n:=9) ho h (by omega)
 obtain⟨G,hG⟩:=dGp (n:=8) ho h (by omega)
 obtain⟨U,hU⟩:=rLp (n:=7) ho h (by omega)
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,
  show Nat.choose 9 6=84 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 4=70 by decide,
  show Nat.choose 8 3=56 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 3=35 by decide,
  Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
 apply f46 (f45 (n:=1260) Dp Dp)
 refine⟨8*B-45*G+72*U,?_⟩
 linear_combination 8*hB-45*hG+72*hU
theorem j72(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:8≤ m)(hz₀:iter 0 3 (iter 1 6 H)=0)(hj:j≤1):
  aGg α∣aHn α β (iter 0 j (iter 0 4 (iter 1 5 H))):=by
 have hz':iter 0 4 (iter 1 6 H)=0:=by rw[nzd,hz₀,map_zero]
 interval_cases j
 · rw[kSm]
   have hz:=hz₀
   obtain⟨B,hB⟩:=nzJ (n:=9) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply f46 (f45 (n:=126) Dp Dp)
   refine⟨B,?_⟩
   apply mul_left_cancel₀ (aGh α)
   linear_combination hB
 · rw[rLi,←nzd]
   have hz:=hz'
   obtain⟨B,hB⟩:=nzJ (n:=10) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,
    show Nat.choose 10 6=210 by decide,
    show Nat.choose 10 5=252 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply f46 (f45 (n:=252) Dp Dp)
   refine⟨B,?_⟩
   apply mul_left_cancel₀ (aGh α)
   linear_combination hB
theorem uED(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:8≤ m)(hz₀:iter 0 3 (iter 1 6 H)=0)(hj:j≤1):
  aGg α∣aHn α β (iter 0 j (iter 0 4 (iter 1 4 (pd 2 H)))):=by
 have hz':iter 0 4 (iter 1 6 H)=0:=by rw[nzd,hz₀,map_zero]
 interval_cases j
 · rw[kSm]
   have hz:=hz₀
   obtain⟨B,hB⟩:=dGp (n:=8) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 3=56 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply f46 (f45 (n:=140) Dp Dp)
   refine⟨56*aHn α β (iter 0 4 (iter 1 5 H)) -
    112*aHn α β (iter 0 5 (iter 1 3 (pd 2 H)))-aGg α*B,?_⟩
   linear_combination -hB
 · rw[rLi,←nzd]
   have hz:=hz'
   obtain⟨B,hB⟩:=dGp (n:=9) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,khN 1 0,←kSk 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    show Nat.choose 9 3=84 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply f46 (f45 (n:=252) Dp Dp)
   refine⟨126*aHn α β (iter 0 5 (iter 1 5 H)) -
    168*aHn α β (iter 0 6 (iter 1 3 (pd 2 H)))-aGg α*B,?_⟩
   linear_combination -hB
end Triple
end aaa.adI
end
end SlopeRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
theorem kSl(i:Coord)(hn:iter i n F≠0):F≠0:=by
 induction n with
 | zero=>exact hn
 | succ n ih=>
  apply ih
  intro he
  rw[nzd,he,map_zero] at hn
  exact hn rfl
theorem kSj(i:Coord)(hn:iter i n F≠0)(d:ℕ):
  altitude d (iter i n F)+n*d≤altitude d F:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[nzd] at hn ⊢
  have h:=ih (fun he=>hn (by rw[he,map_zero]))
  rw[Nat.succ_mul]
  have:=aKW i hn d
  omega
theorem uEA(i:Coord)(n:ℕ)(H:ahI k):
  aTw (iter i n H)≤aTw H-n*adH.slope i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[nzd,Nat.succ_mul,←Nat.sub_sub]
  exact(weightedTotalDegree_pderiv_le_sub adH.slope i _).trans (Nat.sub_le_sub_right ih _)
theorem igG(hs:aTw F≤1):Raw.index F≤0∧F.totalDegree≤1:=by
 refine⟨?_,(aTr F).1.trans hs⟩
 apply Finset.sup_le
 intro x hx
 have h:Finsupp.weight adH.slope x≤1:=(Finset.le_sup (f:=Finsupp.weight adH.slope) hx).trans hs
 change ord x≤0
 rw[ad8]
 rw[aei,adW] at h
 omega
theorem kSo(i:Coord)(hh:y i+n<2130706433)
  (h:H.coeff (y+Finsupp.single i n)≠0):
  (iter i n H).coeff y≠0:=by
 induction n generalizing H with
 | zero=>simpa only[kSm,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[kSk]
  apply ih (by omega)
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,←Finsupp.single_add]
  apply mul_ne_zero h
  have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  simpa only[map_natCast,Nat.cast_add_one,map_add,map_one,Polynomial.C_ne_zero] using
   (Polynomial.C_ne_zero.mpr hv)
theorem uEE(hx:x∈H.support)(h₀:x 0=3)(h₁:x 1=6)(h₂:x 2=0)(h₃:x 3=0):
  iter 0 3 (iter 1 6 H)≠0:=by
 have he:x=(0:Shape)+Finsupp.single 0 3+Finsupp.single 1 6:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=kSo 0 (by simp) (kSo 1 (by simp) hn)
 intro hz
 exact hh (by simp[hz])
theorem uEz(hx:x∈H.support)(h₀:x 0=5)(h₁:x 1=5)(h₂:x 2=0)(h₃:x 3=0):
  iter 0 4 (iter 1 5 H)≠0:=by
 have he:x=Finsupp.single 0 1+Finsupp.single 0 4+Finsupp.single 1 5:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=kSo 0 (by simp) (kSo 1 (by simp) hn)
 intro hz
 exact hh (by simp[hz])
theorem uEC(hx:x∈H.support)(h₀:x 0=5)(h₁:x 1=4)(h₂:x 2=1)(h₃:x 3=0):
  iter 0 4 (iter 1 4 (pd 2 H))≠0:=by
 have he:x=Finsupp.single 0 1+Finsupp.single 0 4 +
   Finsupp.single 1 4+Finsupp.single 2 1:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=kSo 0 (by simp) (kSo 1 (by simp) (kSo 2 (by simp) hn))
 rw[rLi] at hh
 intro hz
 exact hh (by simp[hz])
end Triple
end aaa.adI
end
end
section
section SlopeRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace fZ2
theorem j7M{α β:k}(hs:aTw F≤0)
  (h:aGg α^m∣aHn α β F):aGg α^m∣F:=by
 have hi:=(igG (show aTw F≤1 by omega)).1
 have hd:=(aTr F).1.trans hs
 refine kSn (β:=β) hi hd (by decide) ?_
 intro j hj
 rw[show j=0 by omega,kSm]
 exact h
def cut(x:Shape)(H:ahI k):=
 iter 0 (x 0) (iter 1 (x 1) (iter 2 (x 2) (iter 3 (x 3) H)))
theorem hJp(hn:cut x H≠0)(d:ℕ):
  altitude d (cut x H)+x.degree*d≤altitude d H:=by
 unfold cut at *
 have h₁:=kSl 0 hn
 have h₂:=kSl 1 h₁
 have h₃:=kSl 2 h₂
 have v₀:=kSj 0 hn d
 have v₁:=kSj 1 h₁ d
 have v₂:=kSj 2 h₂ d
 have v₃:=kSj 3 h₃ d
 simp only[adW,add_mul]
 omega
theorem kSp(i:Coord)(n:ℕ)(h:x∈(iter i n H).support):
  x+Finsupp.single i n∈H.support:=by
 induction n generalizing H with
 | zero=>simpa using h
 | succ n ih=>
  rw[kSk] at h
  have hh:=mem_support_iff.mp (ih h)
  rw[coeff_pderiv,add_assoc,←Finsupp.single_add] at hh
  exact mem_support_iff.mpr (left_ne_zero_of_mul hh)
theorem j6Z(hu:ord x=6)(hm:∀y∈H.support,ord y=6→y.degree≤x.degree)
  (hi:Raw.index H=6):aTw (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=kSp 3 _ (kSp 2 _ (kSp 1 _ (kSp 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤6:=(Finset.le_sup (f:=fun z:Shape=>ord z) h).trans hi.le
 have he:ord (y+x)=6:=by
  rw[ad8] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[map_add Finsupp.degree,adW] at hd
 rw[aei,adW]
 omega
theorem j60(hx:x∈H.support)(hd:x.degree≤16):cut x H≠0:=by
 have hu:x=(0:Shape)+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1) +
   Finsupp.single 2 (x 2)+Finsupp.single 3 (x 3):=by ext i;fin_cases i<;>simp
 have hn:=mem_support_iff.mp hx
 rw[hu] at hn
 rw[adW] at hd
 have he:=kSo 0 (by simp;omega) (kSo 1 (by simp;omega)
  (kSo 2 (by simp;omega) (kSo 3 (by simp;omega) hn)))
 intro h
 unfold cut at h
 rw[h] at he
 exact he rfl
theorem j7N(ht:bgm.bgp H≤1):pd 3 (pd 3 H)=0:=by
 by_contra hz
 obtain⟨x,hx⟩:=support_nonempty.mpr hz
 have h:=kSp 3 2 (H:=H) (x:=x) hx
 have hl:=(Finset.le_sup (f:=Finsupp.weight bgm.tag) h).trans ht
 rw[bgm.aem,Finsupp.add_apply,Finsupp.single_eq_same] at hl
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem budget(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,aGg (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣aHn (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=j60 hv ((le_totalDegree hv).trans hb)
 have ad3:=hJp hn d
 have hs:=j6Z hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←bgm.aem]
  exact(Finset.le_sup (f:=Finsupp.weight bgm.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=aLh (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  aIm.mp (j7M hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.af6 d _ y hy
 unfold R at hv
 omega
end fZ2
end Triple
end aaa.adI
end
end SlopeRows
end
section
section SlopeRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open aaa.adH
namespace m9e
variable(α β:k)
local notation "T" => aHn α β
local notation "z" => aGg α
private theorem f4Q(F:ahI k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem f4R(F:ahI k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem f4S(F:ahI k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem f4T(F:ahI k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem f4U(F:ahI k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem f4V(F:ahI k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem f3K(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 hi)))))) Dp)
private theorem f3L(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 2 hi))))) Dp)
private theorem f3M(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 2 (f4Z 2 hi)))) Dp)
private theorem f3N(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) Dp)
private theorem f3P(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) Dp)
private theorem j61(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 3 hi)))) Dp)
private theorem j62(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (f4Z 1 (f4Z 2 (f4Z 3 hi))) Dp)
private theorem j63(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (f4Z 2 (f4Z 3 hi)) Dp)
-- Digits read from left to right, outermost derivative first.
local notation "D0" x:max => pd 0 x
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D00" x:max => pd 0 (D0 x)
local notation "D01" x:max => pd 0 (D1 x)
local notation "D02" x:max => pd 0 (D2 x)
local notation "D03" x:max => pd 0 (D3 x)
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D33" x:max => pd 3 (D3 x)
local notation "D000" x:max => pd 0 (D00 x)
local notation "D001" x:max => pd 0 (D01 x)
local notation "D002" x:max => pd 0 (D02 x)
local notation "D003" x:max => pd 0 (D03 x)
local notation "D011" x:max => pd 0 (D11 x)
local notation "D012" x:max => pd 0 (D12 x)
local notation "D013" x:max => pd 0 (D13 x)
local notation "D022" x:max => pd 0 (D22 x)
local notation "D023" x:max => pd 0 (D23 x)
local notation "D033" x:max => pd 0 (D33 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D133" x:max => pd 1 (D33 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D223" x:max => pd 2 (D23 x)
local notation "D0000" x:max => pd 0 (D000 x)
local notation "D0001" x:max => pd 0 (D001 x)
local notation "D0002" x:max => pd 0 (D002 x)
local notation "D0003" x:max => pd 0 (D003 x)
local notation "D0011" x:max => pd 0 (D011 x)
local notation "D0012" x:max => pd 0 (D012 x)
local notation "D0013" x:max => pd 0 (D013 x)
local notation "D0022" x:max => pd 0 (D022 x)
local notation "D0023" x:max => pd 0 (D023 x)
local notation "D0033" x:max => pd 0 (D033 x)
local notation "D0111" x:max => pd 0 (D111 x)
local notation "D0112" x:max => pd 0 (D112 x)
local notation "D0113" x:max => pd 0 (D113 x)
local notation "D0122" x:max => pd 0 (D122 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0133" x:max => pd 0 (D133 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D0223" x:max => pd 0 (D223 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D1123" x:max => pd 1 (D123 x)
local notation "D1222" x:max => pd 1 (D222 x)
local notation "D00000" x:max => pd 0 (D0000 x)
local notation "D00001" x:max => pd 0 (D0001 x)
local notation "D00002" x:max => pd 0 (D0002 x)
local notation "D00003" x:max => pd 0 (D0003 x)
local notation "D00011" x:max => pd 0 (D0011 x)
local notation "D00012" x:max => pd 0 (D0012 x)
local notation "D00013" x:max => pd 0 (D0013 x)
local notation "D00022" x:max => pd 0 (D0022 x)
local notation "D00023" x:max => pd 0 (D0023 x)
local notation "D00033" x:max => pd 0 (D0033 x)
local notation "D00111" x:max => pd 0 (D0111 x)
local notation "D00112" x:max => pd 0 (D0112 x)
local notation "D00113" x:max => pd 0 (D0113 x)
local notation "D00122" x:max => pd 0 (D0122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01111" x:max => pd 0 (D1111 x)
local notation "D01112" x:max => pd 0 (D1112 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "P0" x:max => aJE 0 x
local notation "P1" x:max => aJE 1 x
local notation "P2" x:max => aJE 2 x
local notation "P3" x:max => aJE 3 x
local notation "P00" x:max => aJE 0 (P0 x)
local notation "P01" x:max => aJE 0 (P1 x)
local notation "P02" x:max => aJE 0 (P2 x)
local notation "P03" x:max => aJE 0 (P3 x)
local notation "P11" x:max => aJE 1 (P1 x)
local notation "P12" x:max => aJE 1 (P2 x)
local notation "P13" x:max => aJE 1 (P3 x)
local notation "P22" x:max => aJE 2 (P2 x)
local notation "P23" x:max => aJE 2 (P3 x)
local notation "P33" x:max => aJE 3 (P3 x)
local notation "P000" x:max => aJE 0 (P00 x)
local notation "P001" x:max => aJE 0 (P01 x)
local notation "P002" x:max => aJE 0 (P02 x)
local notation "P003" x:max => aJE 0 (P03 x)
local notation "P011" x:max => aJE 0 (P11 x)
local notation "P012" x:max => aJE 0 (P12 x)
local notation "P013" x:max => aJE 0 (P13 x)
local notation "P022" x:max => aJE 0 (P22 x)
local notation "P023" x:max => aJE 0 (P23 x)
local notation "P033" x:max => aJE 0 (P33 x)
local notation "P111" x:max => aJE 1 (P11 x)
local notation "P112" x:max => aJE 1 (P12 x)
local notation "P113" x:max => aJE 1 (P13 x)
local notation "P122" x:max => aJE 1 (P22 x)
local notation "P123" x:max => aJE 1 (P23 x)
local notation "P133" x:max => aJE 1 (P33 x)
local notation "P222" x:max => aJE 2 (P22 x)
local notation "P223" x:max => aJE 2 (P23 x)
local notation "P0000" x:max => aJE 0 (P000 x)
local notation "P0001" x:max => aJE 0 (P001 x)
local notation "P0002" x:max => aJE 0 (P002 x)
local notation "P0003" x:max => aJE 0 (P003 x)
local notation "P0011" x:max => aJE 0 (P011 x)
local notation "P0012" x:max => aJE 0 (P012 x)
local notation "P0013" x:max => aJE 0 (P013 x)
local notation "P0022" x:max => aJE 0 (P022 x)
local notation "P0023" x:max => aJE 0 (P023 x)
local notation "P0033" x:max => aJE 0 (P033 x)
local notation "P0111" x:max => aJE 0 (P111 x)
local notation "P0112" x:max => aJE 0 (P112 x)
local notation "P0113" x:max => aJE 0 (P113 x)
local notation "P0122" x:max => aJE 0 (P122 x)
local notation "P0123" x:max => aJE 0 (P123 x)
local notation "P0133" x:max => aJE 0 (P133 x)
local notation "P0222" x:max => aJE 0 (P222 x)
local notation "P0223" x:max => aJE 0 (P223 x)
local notation "P1111" x:max => aJE 1 (P111 x)
local notation "P1112" x:max => aJE 1 (P112 x)
local notation "P1113" x:max => aJE 1 (P113 x)
local notation "P1122" x:max => aJE 1 (P122 x)
local notation "P1123" x:max => aJE 1 (P123 x)
local notation "P1222" x:max => aJE 1 (P222 x)
local notation "P00000" x:max => aJE 0 (P0000 x)
local notation "P00001" x:max => aJE 0 (P0001 x)
local notation "P00002" x:max => aJE 0 (P0002 x)
local notation "P00003" x:max => aJE 0 (P0003 x)
local notation "P00011" x:max => aJE 0 (P0011 x)
local notation "P00012" x:max => aJE 0 (P0012 x)
local notation "P00013" x:max => aJE 0 (P0013 x)
local notation "P00022" x:max => aJE 0 (P0022 x)
local notation "P00023" x:max => aJE 0 (P0023 x)
local notation "P00033" x:max => aJE 0 (P0033 x)
local notation "P00111" x:max => aJE 0 (P0111 x)
local notation "P00112" x:max => aJE 0 (P0112 x)
local notation "P00113" x:max => aJE 0 (P0113 x)
local notation "P00122" x:max => aJE 0 (P0122 x)
local notation "P00123" x:max => aJE 0 (P0123 x)
local notation "P00222" x:max => aJE 0 (P0222 x)
local notation "P01111" x:max => aJE 0 (P1111 x)
local notation "P01112" x:max => aJE 0 (P1112 x)
local notation "P01113" x:max => aJE 0 (P1113 x)
local notation "P11111" x:max => aJE 1 (P1111 x)
local notation "P11112" x:max => aJE 1 (P1112 x)
local infixl:55 " <+|> " => dvd_add
local notation "Rr" h:max => dvd_mul_of_dvd_right h _
local notation "Ll" n:max => dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m n)) _
private theorem ex3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D3 (T H)) =
  (1)*z^4*T (D0 H):=by
 simp only[f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem ex2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D2 (T H)) =
  (1)*z^3*T (D0 H)+(6)*T (D3 H):=by
 simp only[f42,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem ex1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1 (T H)) =
  (1)*z^2*T (D0 H)+(-2)*T (D2 H):=by
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZk(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D03 (T H)) =
  (1)*z^5*T (D00 H)+(1)*z^4*T (D01 H):=by
 rw[ex3 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZI(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D33 (T H)) =
  (1)*z^8*T (D00 H):=by
 rw[ex3 α β hi ht]
 simp only[f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZf(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D02 (T H)) =
  (1)*z^4*T (D00 H)+(1)*z^3*T (D01 H) +
  (6)*z^1*T (D03 H)+(6)*T (D13 H):=by
 rw[ex2 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZH(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D23 (T H)) =
  (1)*z^7*T (D00 H)+(6)*z^4*T (D03 H):=by
 rw[ex3 α β hi ht]
 simp only[f42,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZE(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D22 (T H)) =
  (1)*z^6*T (D00 H)+(12)*z^3*T (D03 H):=by
 rw[ex2 α β hi ht]
 simp only[f42,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,ht]
 all_goals ring1
private theorem mY0(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01 (T H)) =
  (1)*z^3*T (D00 H)+(1)*z^2*T (D01 H) +
  (-2)*z^1*T (D02 H)+(-2)*T (D12 H):=by
 rw[ex1 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZC(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D13 (T H)) =
  (1)*z^6*T (D00 H)+(-2)*z^4*T (D02 H):=by
 rw[ex3 α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZy(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D12 (T H)) =
  (1)*z^5*T (D00 H)+(-2)*z^3*T (D02 H) +
  (6)*z^2*T (D03 H)+(-12)*T (D23 H):=by
 rw[ex2 α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZm(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11 (T H)) =
  (1)*z^4*T (D00 H)+(-4)*z^2*T (D02 H) +
  (4)*T (D22 H):=by
 rw[ex1 α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYY(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D003 (T H)) =
  (1)*z^6*T (D000 H)+(2)*z^5*T (D001 H) +
  (1)*z^4*T (D011 H):=by
 rw[mZk α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZl(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D033 (T H)) =
  (1)*z^9*T (D000 H)+(1)*z^8*T (D001 H):=by
 rw[mZI α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYU(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D002 (T H)) =
  (1)*z^5*T (D000 H)+(2)*z^4*T (D001 H) +
  (1)*z^3*T (D011 H)+(6)*z^2*T (D003 H) +
  (12)*z^1*T (D013 H)+(6)*T (D113 H):=by
 rw[mZf α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZj(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D023 (T H)) =
  (1)*z^8*T (D000 H)+(1)*z^7*T (D001 H) +
  (6)*z^5*T (D003 H)+(6)*z^4*T (D013 H):=by
 rw[mZH α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZG(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D223 (T H)) =
  (1)*z^10*T (D000 H)+(12)*z^7*T (D003 H):=by
 rw[mZH α β hi ht]
 simp only[f42,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,ht]
 all_goals ring1
private theorem mZF(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D222 (T H)) =
  (1)*z^9*T (D000 H)+(18)*z^6*T (D003 H):=by
 rw[mZE α β hi ht]
 simp only[f42,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,ht]
 all_goals ring1
private theorem mYH(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D001 (T H)) =
  (1)*z^4*T (D000 H)+(2)*z^3*T (D001 H) +
  (1)*z^2*T (D011 H)+(-2)*z^2*T (D002 H) +
  (-4)*z^1*T (D012 H)+(-2)*T (D112 H):=by
 rw[mY0 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZd(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D013 (T H)) =
  (1)*z^7*T (D000 H)+(1)*z^6*T (D001 H) +
  (-2)*z^5*T (D002 H)+(-2)*z^4*T (D012 H):=by
 rw[mZC α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZD(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D133 (T H)) =
  (1)*z^10*T (D000 H)+(-2)*z^8*T (D002 H):=by
 rw[mZI α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZa(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D012 (T H)) =
  (1)*z^6*T (D000 H)+(1)*z^5*T (D001 H) +
  (-2)*z^4*T (D002 H)+(-2)*z^3*T (D012 H) +
  (6)*z^3*T (D003 H)+(6)*z^2*T (D013 H) +
  (-12)*z^1*T (D023 H)+(-12)*T (D123 H):=by
 rw[mZy α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZB(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D123 (T H)) =
  (1)*z^9*T (D000 H)+(-2)*z^7*T (D002 H) +
  (6)*z^6*T (D003 H)+(-12)*z^4*T (D023 H):=by
 rw[mZH α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZz(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D122 (T H)) =
  (1)*z^8*T (D000 H)+(-2)*z^6*T (D002 H) +
  (12)*z^5*T (D003 H)+(-24)*z^3*T (D023 H):=by
 rw[mZE α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mY1(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D011 (T H)) =
  (1)*z^5*T (D000 H)+(1)*z^4*T (D001 H) +
  (-4)*z^3*T (D002 H)+(-4)*z^2*T (D012 H) +
  (4)*z^1*T (D022 H)+(4)*T (D122 H):=by
 rw[mZm α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZx(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D113 (T H)) =
  (1)*z^8*T (D000 H)+(-4)*z^6*T (D002 H) +
  (4)*z^4*T (D022 H):=by
 rw[mZC α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZu(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D112 (T H)) =
  (1)*z^7*T (D000 H)+(-4)*z^5*T (D002 H) +
  (4)*z^3*T (D022 H)+(6)*z^4*T (D003 H) +
  (-24)*z^2*T (D023 H):=by
 rw[mZy α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,j63 hi]
 all_goals ring1
private theorem mZn(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D111 (T H)) =
  (1)*z^6*T (D000 H)+(-6)*z^4*T (D002 H) +
  (12)*z^2*T (D022 H)+(-8)*T (D222 H):=by
 rw[mZm α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYF(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0003 (T H)) =
  (1)*z^7*T (D0000 H)+(3)*z^6*T (D0001 H) +
  (3)*z^5*T (D0011 H)+(1)*z^4*T (D0111 H):=by
 rw[mYY α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYZ(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0033 (T H)) =
  (1)*z^10*T (D0000 H)+(2)*z^9*T (D0001 H) +
  (1)*z^8*T (D0011 H):=by
 rw[mZl α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYB(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0002 (T H)) =
  (1)*z^6*T (D0000 H)+(3)*z^5*T (D0001 H) +
  (3)*z^4*T (D0011 H)+(1)*z^3*T (D0111 H) +
  (6)*z^3*T (D0003 H)+(18)*z^2*T (D0013 H) +
  (18)*z^1*T (D0113 H)+(6)*T (D1113 H):=by
 rw[mYU α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYX(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0023 (T H)) =
  (1)*z^9*T (D0000 H)+(2)*z^8*T (D0001 H) +
  (1)*z^7*T (D0011 H)+(6)*z^6*T (D0003 H) +
  (12)*z^5*T (D0013 H)+(6)*z^4*T (D0113 H):=by
 rw[mZj α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZh(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0222 (T H)) =
  (1)*z^10*T (D0000 H)+(1)*z^9*T (D0001 H) +
  (18)*z^7*T (D0003 H)+(18)*z^6*T (D0013 H):=by
 rw[mZF α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYq(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0001 (T H)) =
  (1)*z^5*T (D0000 H)+(3)*z^4*T (D0001 H) +
  (3)*z^3*T (D0011 H)+(1)*z^2*T (D0111 H) +
  (-2)*z^3*T (D0002 H)+(-6)*z^2*T (D0012 H) +
  (-6)*z^1*T (D0112 H)+(-2)*T (D1112 H):=by
 rw[mYH α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYT(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0013 (T H)) =
  (1)*z^8*T (D0000 H)+(2)*z^7*T (D0001 H) +
  (1)*z^6*T (D0011 H)+(-2)*z^6*T (D0002 H) +
  (-4)*z^5*T (D0012 H)+(-2)*z^4*T (D0112 H):=by
 rw[mZd α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZc(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0123 (T H)) =
  (1)*z^10*T (D0000 H)+(1)*z^9*T (D0001 H) +
  (-2)*z^8*T (D0002 H)+(-2)*z^7*T (D0012 H) +
  (6)*z^7*T (D0003 H)+(6)*z^6*T (D0013 H) +
  (-12)*z^5*T (D0023 H)+(-12)*z^4*T (D0123 H):=by
 rw[mZB α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZb(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0122 (T H)) =
  (1)*z^9*T (D0000 H)+(1)*z^8*T (D0001 H) +
  (-2)*z^7*T (D0002 H)+(-2)*z^6*T (D0012 H) +
  (12)*z^6*T (D0003 H)+(12)*z^5*T (D0013 H) +
  (-24)*z^4*T (D0023 H)+(-24)*z^3*T (D0123 H):=by
 rw[mZz α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYI(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0011 (T H)) =
  (1)*z^6*T (D0000 H)+(2)*z^5*T (D0001 H) +
  (1)*z^4*T (D0011 H)+(-4)*z^4*T (D0002 H) +
  (-8)*z^3*T (D0012 H)+(-4)*z^2*T (D0112 H) +
  (4)*z^2*T (D0022 H)+(8)*z^1*T (D0122 H) +
  (4)*T (D1122 H):=by
 rw[mY1 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mY9(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0113 (T H)) =
  (1)*z^9*T (D0000 H)+(1)*z^8*T (D0001 H) +
  (-4)*z^7*T (D0002 H)+(-4)*z^6*T (D0012 H) +
  (4)*z^5*T (D0022 H)+(4)*z^4*T (D0122 H):=by
 rw[mZx α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mY8(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0112 (T H)) =
  (1)*z^8*T (D0000 H)+(1)*z^7*T (D0001 H) +
  (-4)*z^6*T (D0002 H)+(-4)*z^5*T (D0012 H) +
  (4)*z^4*T (D0022 H)+(4)*z^3*T (D0122 H) +
  (6)*z^5*T (D0003 H)+(6)*z^4*T (D0013 H) +
  (-24)*z^3*T (D0023 H)+(-24)*z^2*T (D0123 H):=by
 rw[mZu α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mY2(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D0111 (T H)) =
  (1)*z^7*T (D0000 H)+(1)*z^6*T (D0001 H) +
  (-6)*z^5*T (D0002 H)+(-6)*z^4*T (D0012 H) +
  (12)*z^3*T (D0022 H)+(12)*z^2*T (D0122 H) +
  (-8)*z^1*T (D0222 H):=by
 rw[mZn α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3N hi]
 all_goals ring1
private theorem mZt(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1113 (T H)) =
  (1)*z^10*T (D0000 H)+(-6)*z^8*T (D0002 H) +
  (12)*z^6*T (D0022 H)+(-8)*z^4*T (D0222 H):=by
 rw[mZx α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mZs(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1112 (T H)) =
  (1)*z^9*T (D0000 H)+(-6)*z^7*T (D0002 H) +
  (12)*z^5*T (D0022 H)+(-8)*z^3*T (D0222 H) +
  (6)*z^6*T (D0003 H)+(-36)*z^4*T (D0023 H):=by
 rw[mZu α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,j63 hi]
 all_goals ring1
private theorem mZo(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D1111 (T H)) =
  (1)*z^8*T (D0000 H)+(-8)*z^6*T (D0002 H) +
  (24)*z^4*T (D0022 H)+(-32)*z^2*T (D0222 H):=by
 rw[mZn α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3P hi]
 all_goals ring1
private theorem mYo(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00003 (T H)) =
  (1)*z^8*T (D00000 H)+(4)*z^7*T (D00001 H) +
  (6)*z^6*T (D00011 H)+(4)*z^5*T (D00111 H) +
  (1)*z^4*T (D01111 H):=by
 rw[mYF α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYG(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00033 (T H)) =
  (1)*z^11*T (D00000 H)+(3)*z^10*T (D00001 H) +
  (3)*z^9*T (D00011 H)+(1)*z^8*T (D00111 H):=by
 rw[mYZ α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYl(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00002 (T H)) =
  (1)*z^7*T (D00000 H)+(4)*z^6*T (D00001 H) +
  (6)*z^5*T (D00011 H)+(4)*z^4*T (D00111 H) +
  (1)*z^3*T (D01111 H)+(6)*z^4*T (D00003 H) +
  (24)*z^3*T (D00013 H)+(36)*z^2*T (D00113 H) +
  (24)*z^1*T (D01113 H):=by
 rw[mYB α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,j61 hi]
 all_goals ring1
private theorem mYE(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00023 (T H)) =
  (1)*z^10*T (D00000 H)+(3)*z^9*T (D00001 H) +
  (3)*z^8*T (D00011 H)+(1)*z^7*T (D00111 H) +
  (6)*z^7*T (D00003 H)+(18)*z^6*T (D00013 H) +
  (18)*z^5*T (D00113 H)+(6)*z^4*T (D01113 H):=by
 rw[mYX α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYW(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00222 (T H)) =
  (1)*z^11*T (D00000 H)+(2)*z^10*T (D00001 H) +
  (1)*z^9*T (D00011 H)+(18)*z^8*T (D00003 H) +
  (36)*z^7*T (D00013 H)+(18)*z^6*T (D00113 H):=by
 rw[mZh α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYc(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00001 (T H)) =
  (1)*z^6*T (D00000 H)+(4)*z^5*T (D00001 H) +
  (6)*z^4*T (D00011 H)+(4)*z^3*T (D00111 H) +
  (1)*z^2*T (D01111 H)+(-2)*z^4*T (D00002 H) +
  (-8)*z^3*T (D00012 H)+(-12)*z^2*T (D00112 H) +
  (-8)*z^1*T (D01112 H)+(-2)*T (D11112 H):=by
 rw[mYq α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYA(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00013 (T H)) =
  (1)*z^9*T (D00000 H)+(3)*z^8*T (D00001 H) +
  (3)*z^7*T (D00011 H)+(1)*z^6*T (D00111 H) +
  (-2)*z^7*T (D00002 H)+(-6)*z^6*T (D00012 H) +
  (-6)*z^5*T (D00112 H)+(-2)*z^4*T (D01112 H):=by
 rw[mYT α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYS(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00123 (T H)) =
  (1)*z^11*T (D00000 H)+(2)*z^10*T (D00001 H) +
  (1)*z^9*T (D00011 H)+(-2)*z^9*T (D00002 H) +
  (-4)*z^8*T (D00012 H)+(-2)*z^7*T (D00112 H) +
  (6)*z^8*T (D00003 H)+(12)*z^7*T (D00013 H) +
  (6)*z^6*T (D00113 H)+(-12)*z^6*T (D00023 H) +
  (-24)*z^5*T (D00123 H):=by
 rw[mZc α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,j62 hi]
 all_goals ring1
private theorem mYR(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00122 (T H)) =
  (1)*z^10*T (D00000 H)+(2)*z^9*T (D00001 H) +
  (1)*z^8*T (D00011 H)+(-2)*z^8*T (D00002 H) +
  (-4)*z^7*T (D00012 H)+(-2)*z^6*T (D00112 H) +
  (12)*z^7*T (D00003 H)+(24)*z^6*T (D00013 H) +
  (12)*z^5*T (D00113 H)+(-24)*z^5*T (D00023 H) +
  (-48)*z^4*T (D00123 H):=by
 rw[mZb α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,j62 hi]
 all_goals ring1
private theorem mYr(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00011 (T H)) =
  (1)*z^7*T (D00000 H)+(3)*z^6*T (D00001 H) +
  (3)*z^5*T (D00011 H)+(1)*z^4*T (D00111 H) +
  (-4)*z^5*T (D00002 H)+(-12)*z^4*T (D00012 H) +
  (-12)*z^3*T (D00112 H)+(-4)*z^2*T (D01112 H) +
  (4)*z^3*T (D00022 H)+(12)*z^2*T (D00122 H) +
  (12)*z^1*T (D01122 H):=by
 rw[mYI α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3M hi]
 all_goals ring1
private theorem mYP(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00113 (T H)) =
  (1)*z^10*T (D00000 H)+(2)*z^9*T (D00001 H) +
  (1)*z^8*T (D00011 H)+(-4)*z^8*T (D00002 H) +
  (-8)*z^7*T (D00012 H)+(-4)*z^6*T (D00112 H) +
  (4)*z^6*T (D00022 H)+(8)*z^5*T (D00122 H) +
  (4)*z^4*T (D01122 H):=by
 rw[mY9 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V]
 all_goals ring1
private theorem mYO(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00112 (T H)) =
  (1)*z^9*T (D00000 H)+(2)*z^8*T (D00001 H) +
  (1)*z^7*T (D00011 H)+(-4)*z^7*T (D00002 H) +
  (-8)*z^6*T (D00012 H)+(-4)*z^5*T (D00112 H) +
  (4)*z^5*T (D00022 H)+(8)*z^4*T (D00122 H) +
  (4)*z^3*T (D01122 H)+(6)*z^6*T (D00003 H) +
  (12)*z^5*T (D00013 H)+(6)*z^4*T (D00113 H) +
  (-24)*z^4*T (D00023 H)+(-48)*z^3*T (D00123 H):=by
 rw[mY8 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,j62 hi]
 all_goals ring1
private theorem mYJ(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D00111 (T H)) =
  (1)*z^8*T (D00000 H)+(2)*z^7*T (D00001 H) +
  (1)*z^6*T (D00011 H)+(-6)*z^6*T (D00002 H) +
  (-12)*z^5*T (D00012 H)+(-6)*z^4*T (D00112 H) +
  (12)*z^4*T (D00022 H)+(24)*z^3*T (D00122 H) +
  (12)*z^2*T (D01122 H)+(-8)*z^2*T (D00222 H):=by
 rw[mY2 α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3N hi]
 all_goals ring1
private theorem mY7(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01113 (T H)) =
  (1)*z^11*T (D00000 H)+(1)*z^10*T (D00001 H) +
  (-6)*z^9*T (D00002 H)+(-6)*z^8*T (D00012 H) +
  (12)*z^7*T (D00022 H)+(12)*z^6*T (D00122 H) +
  (-8)*z^5*T (D00222 H):=by
 rw[mZt α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3N hi]
 all_goals ring1
private theorem mY6(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01112 (T H)) =
  (1)*z^10*T (D00000 H)+(1)*z^9*T (D00001 H) +
  (-6)*z^8*T (D00002 H)+(-6)*z^7*T (D00012 H) +
  (12)*z^6*T (D00022 H)+(12)*z^5*T (D00122 H) +
  (-8)*z^4*T (D00222 H)+(6)*z^7*T (D00003 H) +
  (6)*z^6*T (D00013 H)+(-36)*z^5*T (D00023 H) +
  (-36)*z^4*T (D00123 H):=by
 rw[mZs α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3N hi]
 all_goals ring1
private theorem mY3(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D01111 (T H)) =
  (1)*z^9*T (D00000 H)+(1)*z^8*T (D00001 H) +
  (-8)*z^7*T (D00002 H)+(-8)*z^6*T (D00012 H) +
  (24)*z^5*T (D00022 H)+(24)*z^4*T (D00122 H) +
  (-32)*z^3*T (D00222 H):=by
 rw[mZo α β hi ht]
 simp only[f40,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3N hi]
 all_goals ring1
private theorem mZr(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11112 (T H)) =
  (1)*z^11*T (D00000 H)+(-8)*z^9*T (D00002 H) +
  (24)*z^7*T (D00022 H)+(-32)*z^5*T (D00222 H) +
  (6)*z^8*T (D00003 H)+(-48)*z^6*T (D00023 H):=by
 rw[mZs α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3P hi,j63 hi]
 all_goals ring1
private theorem mZp(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0):
  (D11111 (T H)) =
  (1)*z^10*T (D00000 H)+(-10)*z^8*T (D00002 H) +
  (40)*z^6*T (D00022 H)+(-80)*z^4*T (D00222 H):=by
 rw[mZo α β hi ht]
 simp only[f41,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,f4Q,f4R,f4S,f4T,f4U,f4V,f3P hi]
 all_goals ring1
theorem m9l(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply aHI (m:=min m 10) (w:=4)
 apply f46 (f45 (n:=8) Dp Dp)
 have eq:(8:ahI k)*(z^4*T (D222 H)) =
  ((-1)*z^4)*(D111 (T H))+((3)*z^2)*(D113 (T H))+((-3)*z^0)*(D133 (T H))+z^10*((1)*z^0*T (D000 H)):=by
  rw[mZn α β hi ht,mZx α β hi ht,mZD α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P111 h₀) <+|> Rr (P113 h₀) <+|> Rr (P133 h₀) <+|> Ll 10
theorem m9k(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-4)∣T (D123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply aHI (m:=min m 10) (w:=4)
 apply f46 (f45 (n:=24) Dp Dp)
 have eq:(24:ahI k)*(z^4*T (D123 H)) =
  ((-2)*z^4)*(D012 (T H))+((2)*z^3)*(D013 (T H))+((2)*z^2)*(D023 (T H))+((-2)*z^1)*(D033 (T H))+((2)*z^1)*(D123 (T H))+((-2)*z^0)*(D133 (T H))+((-1)*z^0)*(D223 (T H))+z^10*((1)*z^0*T (D000 H)):=by
  rw[mZa α β hi ht,mZd α β hi ht,mZj α β hi ht,mZl α β hi ht,mZB α β hi ht,mZD α β hi ht,mZG α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P012 h₀) <+|> Rr (P013 h₀) <+|> Rr (P023 h₀) <+|> Rr (P033 h₀) <+|> Rr (P123 h₀) <+|> Rr (P133 h₀) <+|> Rr (P223 h₀) <+|> Ll 10
theorem m9j(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D11112 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply aHI (m:=min m 10) (w:=5)
 apply f46 (f45 (n:=10) Dp Dp)
 have eq:(10:ahI k)*(z^5*T (D11112 H)) =
  ((-5)*z^5)*(D00001 (T H))+((5)*z^3)*(D00003 (T H))+((10)*z^4)*(D00011 (T H))+((-10)*z^0)*(D00033 (T H))+((-10)*z^3)*(D00111 (T H))+((30)*z^2)*(D00112 (T H))+((-30)*z^1)*(D00113 (T H))+((-60)*z^1)*(D00122 (T H))+((60)*z^0)*(D00123 (T H))+((10)*z^0)*(D00222 (T H))+((5)*z^2)*(D01111 (T H))+((-1)*z^1)*(D11111 (T H))+z^10*((-4)*z^1*T (D00000 H)+(-5)*z^0*T (D00001 H)):=by
  rw[mYc α β hi ht,mYo α β hi ht,mYr α β hi ht,mYG α β hi ht,mYJ α β hi ht,mYO α β hi ht,mYP α β hi ht,mYR α β hi ht,mYS α β hi ht,mYW α β hi ht,mY3 α β hi ht,mZp α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00001 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P11111 h₀) <+|> Ll 10
theorem m9i(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01122 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply aHI (m:=min m 10) (w:=5)
 apply f46 (f45 (n:=24) Dp Dp)
 have eq:(24:ahI k)*(z^5*T (D01122 H)) =
  ((6)*z^4)*(D00011 (T H))+((-12)*z^2)*(D00013 (T H))+((6)*z^0)*(D00033 (T H))+((-8)*z^3)*(D00111 (T H))+((-12)*z^2)*(D00112 (T H))+((24)*z^1)*(D00113 (T H))+((24)*z^1)*(D00122 (T H))+((-24)*z^0)*(D00123 (T H))+((-4)*z^0)*(D00222 (T H))+((3)*z^2)*(D01111 (T H))+((-4)*z^0)*(D01113 (T H))+z^10*((1)*z^1*T (D00000 H)+(1)*z^0*T (D00001 H)):=by
  rw[mYr α β hi ht,mYA α β hi ht,mYG α β hi ht,mYJ α β hi ht,mYO α β hi ht,mYP α β hi ht,mYR α β hi ht,mYS α β hi ht,mYW α β hi ht,mY3 α β hi ht,mY7 α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01113 h₀) <+|> Ll 10
theorem m9g(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00222 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply aHI (m:=min m 10) (w:=5)
 apply f46 (f45 (n:=8) Dp Dp)
 have eq:(8:ahI k)*(z^5*T (D00222 H)) =
  ((-1)*z^3)*(D00111 (T H))+((3)*z^2)*(D00112 (T H))+((-3)*z^1)*(D00122 (T H))+((1)*z^0)*(D00222 (T H)):=by
  rw[mYJ α β hi ht,mYO α β hi ht,mYR α β hi ht,mYW α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00222 h₀)
theorem m9h(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D01113 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply aHI (m:=min m 10) (w:=5)
 apply f46 (f45 (n:=120) Dp Dp)
 have eq:(120:ahI k)*(z^5*T (D01113 H)) =
  ((5)*z^4)*(D00002 (T H))+((-5)*z^3)*(D00003 (T H))+((-30)*z^4)*(D00011 (T H))+((60)*z^2)*(D00013 (T H))+((-30)*z^0)*(D00033 (T H))+((60)*z^3)*(D00111 (T H))+((60)*z^2)*(D00112 (T H))+((-150)*z^1)*(D00113 (T H))+((-180)*z^1)*(D00122 (T H))+((180)*z^0)*(D00123 (T H))+((30)*z^0)*(D00222 (T H))+((-45)*z^2)*(D01111 (T H))+((40)*z^1)*(D01112 (T H))+((20)*z^0)*(D01113 (T H))+((12)*z^1)*(D11111 (T H))+((-15)*z^0)*(D11112 (T H))+z^10*((-12)*z^1*T (D00000 H)+(-15)*z^0*T (D00001 H)):=by
  rw[mYl α β hi ht,mYo α β hi ht,mYr α β hi ht,mYA α β hi ht,mYG α β hi ht,mYJ α β hi ht,mYO α β hi ht,mYP α β hi ht,mYR α β hi ht,mYS α β hi ht,mYW α β hi ht,mY3 α β hi ht,mY6 α β hi ht,mY7 α β hi ht,mZp α β hi ht,mZr α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P01113 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10
theorem m9f(hi:Raw.index H≤6)(ht:pd 3 (D3 H)=0)
  (h:z^m∣T H):z^(min m 10-5)∣T (D00123 H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 10)) h
 apply aHI (m:=min m 10) (w:=5)
 apply f46 (f45 (n:=240) Dp Dp)
 have eq:(240:ahI k)*(z^5*T (D00123 H)) =
  ((-5)*z^4)*(D00002 (T H))+((5)*z^3)*(D00003 (T H))+((-10)*z^4)*(D00011 (T H))+((20)*z^2)*(D00013 (T H))+((20)*z^1)*(D00023 (T H))+((-30)*z^0)*(D00033 (T H))+((20)*z^3)*(D00111 (T H))+((20)*z^2)*(D00112 (T H))+((-50)*z^1)*(D00113 (T H))+((-80)*z^1)*(D00122 (T H))+((80)*z^0)*(D00123 (T H))+((10)*z^0)*(D00222 (T H))+((-15)*z^2)*(D01111 (T H))+((20)*z^1)*(D01112 (T H))+((4)*z^1)*(D11111 (T H))+((-5)*z^0)*(D11112 (T H))+z^10*((-4)*z^1*T (D00000 H)+(-5)*z^0*T (D00001 H)):=by
  rw[mYl α β hi ht,mYo α β hi ht,mYr α β hi ht,mYA α β hi ht,mYE α β hi ht,mYG α β hi ht,mYJ α β hi ht,mYO α β hi ht,mYP α β hi ht,mYR α β hi ht,mYS α β hi ht,mYW α β hi ht,mY3 α β hi ht,mY6 α β hi ht,mZp α β hi ht,mZr α β hi ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact Rr (P00002 h₀) <+|> Rr (P00003 h₀) <+|> Rr (P00011 h₀) <+|> Rr (P00013 h₀) <+|> Rr (P00023 h₀) <+|> Rr (P00033 h₀) <+|> Rr (P00111 h₀) <+|> Rr (P00112 h₀) <+|> Rr (P00113 h₀) <+|> Rr (P00122 h₀) <+|> Rr (P00123 h₀) <+|> Rr (P00222 h₀) <+|> Rr (P01111 h₀) <+|> Rr (P01112 h₀) <+|> Rr (P11111 h₀) <+|> Rr (P11112 h₀) <+|> Ll 10
end m9e
end Triple
end aaa.adI
end
end SlopeRows
end
section
section
section
namespace aaa.adH.Tilt
def rK8(b u r χ:ℕ):= ∃a w z p l d c,aap.Tilt.aad b u a w z p r l d c ∧
 bkc b u a w z p 2 r l d c χ
end aaa.adH.Tilt
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem rLc(h:aGg α^m∣aHn α β H)(hm:n+2≤ m)(hn:n+4≤14)
  (ho:Raw.index H≤6):
  dWq α β (pd 2 (pd 2 H)) 2 (n+2) ∧
   dWq α β (pd 3 H) 3 (n+3):=by
 have s11_:nyM α (pd 1 (pd 1 (aHn α β (H)))) 2 (n+2):=front (r:=2) (n:=(n+2)) (aJE 1 (aJE 1 h)) (by omega)
 have s_:dWq α β (H) 6 (n+4):=front (r:=6) (n:=(n+4)) h (by omega)
 have s_0:dWq α β (pd 0 (H)) 6 (n+3):=dWq.down (n:=(n+3)) (r:=6) s_ ho (by omega)
 have s_00:dWq α β (pd 0 (pd 0 (H))) 6 (n+2):=dWq.down (n:=(n+2)) (r:=6) s_0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6)) (by omega)
 have s1_:nyM α (pd 1 (aHn α β (H))) 4 (n+3):=front (r:=4) (n:=(n+3)) (aJE 1 h) (by omega)
 have s_2:dWq α β (pd 2 (H)) 4 (n+3):=rK9 (r:=4) (n:=(n+3)) s1_ s_0
 have s_02:dWq α β (pd 0 (pd 2 (H))) 4 (n+2):=dWq.down (n:=(n+2)) (r:=4) s_2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4)) (by omega)
 have s_20:dWq α β (pd 2 (pd 0 (H))) 4 (n+2):=by rw[pderiv_comm 2 0 (H)];exact s_02
 have s1_0:nyM α (pd 1 (aHn α β (pd 0 (H)))) 4 (n+2):=rLj (r:=4) (n:=(n+2)) s_00 s_20
 have s1_2:nyM α (pd 1 (aHn α β (pd 2 (H)))) 2 (n+2):=rLa (r:=2) (n:=(n+2)) s11_ s1_0
 have s_22:dWq α β (pd 2 (pd 2 (H))) 2 (n+2):=rK9 (r:=2) (n:=(n+2)) s1_2 s_02
 have s2_:nyM α (pd 2 (aHn α β (H))) 3 (n+3):=front (r:=3) (n:=(n+3)) (aJE 2 h) (by omega)
 have s_3:dWq α β (pd 3 (H)) 3 (n+3):=nyV (r:=3) (n:=(n+3)) s2_ s_0
 exact⟨s_22,s_3⟩
theorem rLd(h:aGg α^m∣aHn α β H)(hm:n+2≤ m)(hn:n+4≤14)
  (ho:Raw.index H≤6)(hz:aum H=0):
  aGg α∣aHn α β (iter 0 (n+2) (pd 3 (pd 3 H))):=by
 obtain⟨ha,hb⟩:=rLc h hm hn ho
 obtain⟨hc,hd⟩:=edge (n:=n+1) h hm hn ho
 have h₂:Raw.index (pd 2 H)≤4:=f4Z 2 ho
 have h₂₂:Raw.index (pd 2 (pd 2 H))≤2:=f4Z 2 h₂
 have h₂₂₂:Raw.index (pd 2 (pd 2 (pd 2 H)))≤0:=f4Z 2 h₂₂
 have h₃:Raw.index (pd 3 H)≤3:=f4Z 3 ho
 have h₂₃:Raw.index (pd 2 (pd 3 H))≤1:=f4Z 2 h₃
 have ea:=(dOO h₂₂ (show n+2≤14 by omega) (by omega)).mp (ha _ le_rfl)
 have eb:=(dOO h₃ (show n+3≤14 by omega) (by omega)).mp (hb _ le_rfl)
 have ec:=(dOO h₂₂₂ (show n+1≤14 by omega) (by omega)).mp (hc _ le_rfl)
 have ed:=(dOO h₂₃ (show n+1+1≤14 by omega) (by omega)).mp (hd _ le_rfl)
 rw[Nat.add_sub_cancel] at ea eb ed
 rw[Nat.sub_zero,kSm] at ec
 rw[aum] at hz
 have eq:=congrArg (fun P:ahI k=>aHn α β (iter 0 n P)) hz
 simp only[nzg,nzi,nAw,map_zero,map_add,map_mul,map_ofNat,←kSk 0] at eq
 apply f46 (f45 (n:=216) Dp Dp)
 rw[Nat.cast_ofNat,eq_neg_of_add_eq_zero_right eq]
 exact dvd_neg.mpr (dvd_add (dvd_add (dvd_add
  (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right ec _))
  (dvd_mul_of_dvd_right eb _)) (dvd_mul_of_dvd_right ed _))
theorem rLe(h:aGg α^m∣aHn α β H)(hm:n≤m)(hm₄:4≤m)
  (hn:n+2≤14)(ho:Raw.index H≤6)(hz:aum H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤n):
  aGg α∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 rw[←pow_one (aGg α)]
 apply kSn (β:=β) hr hd (by omega)
 intro j hj
 rw[pow_one]
 by_cases he:j<2
 · have ht:=(dOO hr (show j≤14 by omega) (Nat.zero_le j)).mp
    (rLg (abG (abG h)) (by omega))
   simpa only[Nat.sub_zero,kSm] using ht
 obtain⟨i,rfl⟩:∃i,j=i+2:=⟨j-2,by omega⟩
 exact rLd h (hj.trans hm) (by omega) ho hz
end Triple
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem rLk(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+2+2≤4+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+(-4)*pair α β (pd 0 (pd 2 (H))) n 4+4*pair α β (pd 2 (pd 2 (H))) n 2:=by
 have hd:aGg α^(n+2+2)∣aGg α^4*iter 0 n (pd 1 (pd 1 (aHn α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 1 (aJE 1 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b02,e02⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((f4Z 0 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b22,e22⟩:=twice (α:=α) (β:=β) n 2 (pd 2 (pd 2 (H))) ((f4Z 2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))
 apply rLb (H:=1*b00+(-4)*b02+4*b22) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,rLv 2 2 2 2 ho Dp Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 2]
 linear_combination 1*aGg α^2*e00+(-4)*aGg α^2*e02+4*aGg α^2*e22
theorem rLm(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hM:n+4+2≤2+m):aGg α^2 ∣
   1*pair α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))) n 6+(-8)*pair α β (pd 0 (pd 0 (pd 0 (pd 2 (H))))) n 4+24*pair α β (pd 0 (pd 0 (pd 2 (pd 2 (H))))) n 2+(-32)*pair α β (pd 0 (pd 2 (pd 2 (pd 2 (H))))) n 0:=by
 have hd:aGg α^(n+4+2)∣aGg α^2*iter 0 n (pd 1 (pd 1 (pd 1 (pd 1 (aHn α β H))))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (nzb _ _ (aJE 1 (aJE 1 (aJE 1 (aJE 1 h)))))
 obtain⟨b0000,e0000⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (pd 0 (H))))) ((f4Z 0 ((f4Z 0 ((f4Z 0 ((f4Z 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b0002,e0002⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 0 (pd 2 (H))))) ((f4Z 0 ((f4Z 0 ((f4Z 0 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b0022,e0022⟩:=twice (α:=α) (β:=β) n 2 (pd 0 (pd 0 (pd 2 (pd 2 (H))))) ((f4Z 0 ((f4Z 0 ((f4Z 2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))
 obtain⟨b0222,e0222⟩:=twice (α:=α) (β:=β) n 0 (pd 0 (pd 2 (pd 2 (pd 2 (H))))) ((f4Z 0 ((f4Z 2 ((f4Z 2 ((f4Z 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(2:Coord).val≤0))).trans (by decide:0-(0:Coord).val≤0))
 apply rLb (H:=1*b0000+(-8)*b0002+24*b0022+(-32)*b0222) hd
 simp only[f41,f42,f43,pderiv_mul,lp,l1,f44,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,nze,nzh,nzi,nzg,rLh,
  nzL,rLr,rLs,rLv 2 2 2 2 ho Dp Dp,map_zero,nAw]
 rw[pow_add (aGg α) n 4]
 linear_combination 1*aGg α^4*e0000+(-8)*aGg α^4*e0002+24*aGg α^4*e0022+(-32)*aGg α^4*e0222
theorem rLf(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:9≤ m)(hz:aum H=0):
  aGg α^2∣aHn α β (iter 0 7 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=nzJ (n:=9) ho h (by omega)
 obtain⟨b1,e1⟩:=dGp (n:=8) ho h (by omega)
 obtain⟨b11,e11⟩:=rLk (n:=7) ho h (by omega)
 obtain⟨b1111,e1111⟩:=rLm (n:=5) ho h (by omega)
 obtain⟨b2,e2⟩:=dGq (n:=8) ho h (by omega)
 obtain⟨q6A,e111⟩:=rLl (n:=6) ho h (by omega)
 obtain⟨b12,e12⟩:=rLo (n:=7) ho h (by omega)
 obtain⟨b3,e3⟩:=dGr (n:=8) ho h (by omega)
 obtain⟨q6B,e112⟩:=rLn (n:=6) ho h (by omega)
 obtain⟨b22,e22⟩:=rLq (n:=7) ho h (by omega)
 obtain⟨b13,e13⟩:=rLp (n:=7) ho h (by omega)
 rw[aum] at hz
 have ecrest:=congrArg (fun P:ahI k=>aHn α β (iter 0 5 P)) hz
 simp only[nzg,nzi,nAw,map_zero,map_add,map_mul,map_ofNat,←kSk 0,
  Nat.reduceAdd] at ecrest
 rw[show pd 1 (pd 1 (pd 2 (pd 2 H)))=iter 1 2 (pd 2 (pd 2 H)) by rfl,
  show pd 1 (pd 1 (pd 1 (pd 3 H)))=iter 1 3 (pd 3 H) by rfl] at ecrest
 simp only[pair,term,Nat.reduceSub,khN 1 0,←kSk 0,Nat.reduceAdd,kSm,
  rLi,show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 1=6 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 1=7 by decide,
  show Nat.choose 7 2=21 by decide,
  show Nat.choose 7 3=35 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 2=28 by decide,
  show Nat.choose 8 3=56 by decide,
  show Nat.choose 8 4=70 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e11 e1111 e2 e111 e12 e3 e112 e22 e13
 apply f46 (f45 (n:=1440) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨9*b+(-20)*b1+(-84)*b11+(-14)*b1111+(-96)*b2+112*q6A+336*b12+69*b3+(-168)*q6B+(-44)*b22+(-120)*b13,?_⟩
 linear_combination 9*e+(-20)*e1+(-84)*e11+(-14)*e1111+(-96)*e2+112*e111+336*e12+69*e3+(-168)*e112+(-44)*e22+(-120)*e13+14*ecrest
theorem rLt(h:aGg α^m∣aHn α β H)(hm:9≤ m)
  (ho:Raw.index H≤6)(hz:aum H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤7):
  aGg α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 refine kSn (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=7
 · rw[hj₁]
   exact rLf ho h hm hz
 by_cases hj₂:j=6
 · rw[hj₂]
   exact nzU ho h hm
 exact rLu hr (abG (abG h)) (by omega)
end Triple
end aaa.adI
end
end
end
end
end
section
section
section
section QuadraticContact
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem dVa:
  36*(aGg α*aHn α β (pd 3 (pd 3 H))) =
  aGg α*pd 2 (pd 2 (aHn α β H)) -
  2*pd 2 (pd 3 (aHn α β H)) +
  aGg α^7*aHn α β (pd 0 (pd 0 H)):=by
 simp only[f42,f43,map_add,pderiv_mul,f44,lp,zero_mul,zero_add,pderiv_comm]
 ring1
variable[CharP k 2130706433]
theorem nzK(h:aGg α^m∣aHn α β H):
  aGg α^(min m 7-1)∣aHn α β (pd 3 (pd 3 H)):=by
 apply aHI (m:=min m 7) (w:=1)
 rw[pow_one]
 apply f46 (f45 (n:=36) Dp Dp)
 rw[Nat.cast_ofNat,dVa]
 have h':=dvd_trans (pow_dvd_pow (aGg α) (min_le_left m 7)) h
 exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (aJE 2 (aJE 2 h')) _)
  (dvd_mul_of_dvd_right (aJE 2 (aJE 3 h')) _))
  (dvd_trans (pow_dvd_pow (aGg α) (min_le_right m 7)) (dvd_mul_right ..))
theorem hNE(ht:bgm.bgp H=2):
  pd 3 (pd 3 H)≠0:=by
 rw[bgm.bmU] at ht
 have hx:∃x∈H.support,1<x 3:=by
  by_contra! h
  have:=(degreeOf_le_iff.mpr h:H.degreeOf 3≤1)
  omega
 obtain⟨x,hx,h⟩:=hx
 have h₂:=(le_degreeOf_of_mem_support 3 hx).trans ht.le
 obtain⟨y,rfl⟩:=aoo (show 0<x 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
 obtain⟨z,rfl⟩:=aoo (show 0<y 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h₂
 have hz:z 3=0:=by omega
 intro he
 have hzero:=congrArg (fun f:ahI k=>f.coeff z) he
 have hunit:(1:Polynomial k)+1≠0:=by
  have h₀:(2:k)≠0:=by
   exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  rw[one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
  exact Polynomial.C_ne_zero.mpr h₀
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
  Nat.cast_zero,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
theorem uEP(hn:pd 3 (pd 3 H)≠0)(d:ℕ):
  altitude d (pd 3 (pd 3 H))+2*d≤altitude d H:=by
 have hn':pd 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have:=aKW 3 hn d
 have:=aKW 3 hn' d
 omega
end Triple
end aaa.adI
end
end QuadraticContact
section TripleReserve
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
theorem Trace.uEQ(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (ht:bgm.bgp H=2)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  ∀M,M≤7→(M-1)*178276+2*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 intro M hM
 let F:=pd 3 (pd 3 H)
 have hn:F≠0:=hNE ht
 have hw:Raw.index F≤0:=f4Z 3 (f4Z 3 hu.le)
 have drop (i:Coord) (F:ahI k):(pd i F).totalDegree≤F.totalDegree:=by
  apply Finset.sup_le
  intro x hx
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he
  have hl:(x+Finsupp.single i 1).degree≤F.totalDegree:=
   le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree] at hl
  exact(Nat.le_add_right _ _).trans hl
 have hb:F.totalDegree≤251:=
  (drop 3 _).trans ((drop 3 _).trans (hh.toAtom.degree g.seed))
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.aGa hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.aaR,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (aTn hh.toRich table.toSetup
   (aF7.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=aTj ρ fam hz
 have hdeg:=aKZ (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) F
 have hr:=aLh (J:=J) (μ:=fun i=>min (μ i) 7-1) (aTl ρ) hne
  (fun i hi=>aK1 (hs i hi) (nzK (hp i).divides))
 have hsum:(M-1)*178276≤(∑i∈J,(M-μ i)) + ∑i∈J,(min (μ i) 7-1):=by
  rw[←hc,mul_comm (M-1),←smul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by omega)
 have hfull:=sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i=>M-μ i) (fun _=>Nat.zero_le _)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add hfull ((Nat.add_le_add_right (hr.trans hdeg) _).trans (uEP hn _))
end aaa.aap
end
end TripleReserve
end
section
section TripleCost
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem uEK(hu:Raw.index H≤6)(hd:H.totalDegree≤251):
  (crest H).totalDegree≤251∧Raw.index (crest H)≤0:=by
 have drop (i:Coord) (F:ahI k):(pd i F).totalDegree≤F.totalDegree:=by
  apply Finset.sup_le
  intro x hx
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he
  have hl:(x+Finsupp.single i 1).degree≤F.totalDegree:=
   le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree] at hl
  exact(Nat.le_add_right _ _).trans hl
 have hd' (i j q:Coord):(pd i (pd j (pd q H))).totalDegree≤251:=
  (drop i _).trans ((drop j _).trans ((drop q H).trans hd))
 have hb (i j q:Coord) (hv:i.val+j.val+q.val=6):
   pd i (pd j (pd q H))∈box k 251 0 0:=by
  have ht:=f4Z i (f4Z j (f4Z q hu))
  exact aF7.mpr ⟨hd' _ _ _,by omega⟩
 apply aF7.mp
 unfold crest
 have step (i j q:Coord) (hv:i.val+j.val+q.val=6) (t:ℕ):
   (t:ahI k)* pd i (pd j (pd q H))∈box k 251 0 0:=by
  induction t with
  | zero=>rw[Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
  | succ t ih=>rw[Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
 exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
  (by simpa only[Nat.cast_ofNat] using step 2 2 2 Dp 8)
  (by simpa only[Nat.cast_ofNat] using step 1 2 3 Dp 72))
  (by simpa only[Nat.cast_ofNat] using step 0 3 3 Dp 108))
theorem nCu{P:Polynomial k}(hp:P.natDegree≤d)
  (hn:eval (state P) (crest H)≠0):
  (eval (state P) (crest H)).natDegree+3*d≤altitude d H:=by
 have term (i j q:Coord) (n:ℕ):
   (eval (state P) ((n:ahI k)*pd i (pd j (pd q H)))).natDegree≤altitude d H-3*d:=by
  by_cases he:pd i (pd j (pd q H))=0
  · simp[he]
  have he':pd j (pd q H)≠0:=fun h=>he (by rw[h,map_zero])
  have he'':pd q H≠0:=fun h=>he' (by rw[h,map_zero])
  have h₀:=aKW i he d
  have h₁:=aKW j he' d
  have h₂:=aKW q he'' d
  have h₃:=aKZ hp (pd i (pd j (pd q H)))
  rw[map_mul,map_natCast]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw[←map_natCast (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  omega
 have hm:3*d≤altitude d H:=by
  by_contra! he
  have hz (i j q:Coord):pd i (pd j (pd q H))=0:=by
   by_contra hv
   have h₁:pd j (pd q H)≠0:=fun h=>hv (by rw[h,map_zero])
   have h₂:pd q H≠0:=fun h=>h₁ (by rw[h,map_zero])
   have:=aKW i hv d
   have ha:=aKW j h₁ d
   have hb:=aKW q h₂ d
   omega
  exact hn (by simp only[crest,hz,mul_zero,add_zero,neg_zero,map_zero])
 apply(Nat.le_sub_iff_add_le hm).mp
 rw[crest,map_neg,Polynomial.natDegree_neg,map_add,map_add]
 exact(Polynomial.natDegree_add_le ..).trans (max_le
  ((Polynomial.natDegree_add_le ..).trans (max_le
   (by simpa only[Nat.cast_ofNat] using term 2 2 2 8)
   (by simpa only[Nat.cast_ofNat] using term 1 2 3 72)))
  (by simpa only[Nat.cast_ofNat] using term 0 3 3 108))
end Triple
end aaa.adI
end
end TripleCost
section TripleReserve
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open aaa.adI.Triple
theorem Trace.uEJ(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)(hn:crest H≠0)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))(M:ℕ)(hM:M≤8):
  (M-2)*178276+3*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hb,hw⟩:=uEK hu.le (hh.toAtom.degree g.seed)
 have hd:¬ H∣crest H:=by
  intro h
  have:=Raw.aGa hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.aaR,eval (state ((fam.g z).map ρ)) (crest H)≠0:=by
  by_contra! he
  exact hh.high.not_ge (aTn hh.toRich table.toSetup
   (aF7.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=aTj ρ fam hz
 have hdeg:=nCu ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 have hr:=aLh (J:=J) (μ:=fun i=>min (μ i) 8-2) (aTl ρ) hne
  (fun i hi=>aK1 (hs i hi) (nz7 hu.le (hp i).divides))
 have hsum:(M-2)*178276≤(∑i∈J,(M-μ i)) + ∑i∈J,(min (μ i) 8-2):=by
  rw[←hc,mul_comm (M-2),←smul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by omega)
 have hfull:=sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i=>M-μ i) (fun _=>Nat.zero_le _)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add hfull ((Nat.add_le_add_right hr _).trans hdeg)
end aaa.aap
end
end TripleReserve
end
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem nAW(ht:bgm.bgp H=2):
  pd 3 (pd 3 H)≠0:=by
 rw[bgm.bmU] at ht
 have hx:∃x∈H.support,1<x 3:=by
  by_contra! h
  have:=(degreeOf_le_iff.mpr h:H.degreeOf 3≤1)
  omega
 obtain⟨x,hx,h⟩:=hx
 have h₂:=(le_degreeOf_of_mem_support 3 hx).trans ht.le
 obtain⟨y,rfl⟩:=aoo (show 0<x 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h h₂
 obtain⟨z,rfl⟩:=aoo (show 0<y 3 by omega)
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at h₂
 have hz:z 3=0:=by omega
 intro he
 have hzero:=congrArg (fun f:ahI k=>f.coeff z) he
 have hunit:(1:Polynomial k)+1≠0:=by
  have h₀:(2:k)≠0:=by
   exact_mod_cast (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr Dp
  rw[one_add_one_eq_two,←map_ofNat (Polynomial.C (R:=k))]
  exact Polynomial.C_ne_zero.mpr h₀
 simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,hz,zero_add,Nat.cast_one,
  Nat.cast_zero,mul_one] at hzero
 exact mul_ne_zero (mem_support_iff.mp hx) hunit hzero
theorem nC5(hn:pd 3 (pd 3 H)≠0)(d:ℕ):
  altitude d (pd 3 (pd 3 H))+2*d≤altitude d H:=by
 have hn':pd 3 H≠0:=fun he=>hn (by rw[he,map_zero])
 have:=aKW 3 hn d
 have:=aKW 3 hn' d
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem uER(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H=2)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree=n)(hl:8≤n)(hr:n≤9)(d:ℕ):
  262144+d*(n+2)≤(∑i,(n-μ i))+altitude d H:=by
 have hn:=nAW ht
 obtain⟨x,hx,he⟩:=(pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>y.degree)
 have hx':x.degree=n:=he.symm.trans hd
 let v:=fun i=>if n≤μ i then 1 else (0:ℕ)
 have hv:262144≤(∑i,(n-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have bound:=aLh (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  next hii=>
   apply aIm.mp _ x
   rw[pow_one]
   exact nCt (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
  rw[pow_zero];exact one_dvd _)
 have he':=Raw.af6 d _ x hx
 rw[hx'] at he'
 have hs:=nC5 hn d
 rw[mul_add,mul_comm d 2]
 omega
end Triple
end aaa.adI
end
end
section
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem uEM(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H=2)(hz:aum H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree=n)(hl:8≤n)(hr:n≤9)(d:ℕ):
  262144+d*(n+2)≤(∑i,(n-μ i))+altitude d H:=by
 have hn:=nAW ht
 obtain⟨x,hx,he⟩:=(pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>y.degree)
 have hx':x.degree=n:=he.symm.trans hd
 let v:=fun i=>if n≤μ i then 1 else (0:ℕ)
 have hv:262144≤(∑i,(n-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have bound:=aLh (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  next hii=>
   apply aIm.mp _ x
   rw[pow_one]
   exact rLe (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
  rw[pow_zero];exact one_dvd _)
 have he':=Raw.af6 d _ x hx
 rw[hx'] at he'
 have hs:=nC5 hn d
 rw[mul_add,mul_comm d 2]
 omega
end Triple
end aaa.adI
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
theorem Trace.uEN(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (ht:bgm.bgp H=2)(hz:aum H=0)
  (hl:(pd 3 (pd 3 H)).totalDegree≤7)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i)):
  2*262144+5*178276+2*(131071+D.natDegree) ≤
   (∑i,(9-μ i))+altitude (131071+D.natDegree) H:=by
 let F:=pd 3 (pd 3 H)
 have hn:F≠0:=nAW ht
 have hw:Raw.index F≤0:=f4Z 3 (f4Z 3 hu.le)
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.aGa hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.aaR,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (aTn hh.toRich table.toSetup
   (aF7.mpr ⟨hl.trans (by decide:7≤251),hw.trans (by decide:0≤109)⟩)
   hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz',hne⟩:=hex
 obtain⟨J,hc,hs⟩:=aTj ρ fam hz'
 have hdeg:=aKZ (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
 let v:=fun i=>if i∈J then μ i-2 else min (μ i-7) 2
 have hroot (i:I):aGn (aSW ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>
   apply aK1 (hs i hi)
   simpa only[Nat.sub_sub] using abG (abG (hp i).divides)
  have hdiv:aGg (aSW ρ i)^min (μ i-7) 2∣F:=by
   by_cases h9:9≤μ i
   · rw[min_eq_right (by omega:2≤μ i-7)]
     exact rLt (hp i).divides h9 hu.le hz hl
   by_cases h8:8≤μ i
   · rw[show min (μ i-7) 2=1 by omega,pow_one]
     exact rLe (hp i).divides (by omega:7≤μ i) (by omega) Dp hu.le hz hl
   rw[show min (μ i-7) 2=0 by omega,pow_zero]
   exact one_dvd _
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,aGg,eval_C]
  exact dvd_mul_right _ _
 have hr:=(aLh (J:=univ) (μ:=v) (aTl ρ) hne (fun i _=>hroot i)).trans hdeg
 have hsum:2*262144+5*178276≤(∑i,(9-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then 5 else (0:ℕ))=5*178276:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc];decide
  rw[←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have he:altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤
   altitude (131071+D.natDegree) H:=nC5 hn _
 omega
end aaa.aap
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem uEL(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:7≤ m)  :
  aGg α^2∣aHn α β (iter 0 4 (pd 3 (pd 3 H))):=by
 obtain⟨b22,e22⟩:=rLq (n:=4) ho h (by omega)
 obtain⟨b23,e23⟩:=t6t (n:=4) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,khN 1 0,←kSk 0,Nat.reduceAdd,kSm,
  rLi 1,Nat.cast_zero,zero_mul,show Nat.choose 4 0=1 by decide,
  show Nat.choose 4 2=6 by decide,
  show Nat.choose 4 3=4 by decide,
  show Nat.choose 4 5=0 by decide,
  show Nat.choose 4 6=0 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e22 e23
 apply f46 (f45 (n:=36) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨1*b22+(-2)*b23,?_⟩
 linear_combination 1*e22+(-2)*e23
theorem nAh(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:7≤ m)(hz:crest H=0):
  aGg α^2∣aHn α β (iter 0 5 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=nzJ (n:=7) ho h (by omega)
 obtain⟨b1,e1⟩:=dGp (n:=6) ho h (by omega)
 obtain⟨b2,e2⟩:=dGq (n:=6) ho h (by omega)
 obtain⟨q6A,e111⟩:=rLl (n:=4) ho h (by omega)
 obtain⟨b12,e12⟩:=rLo (n:=5) ho h (by omega)
 obtain⟨b3,e3⟩:=dGr (n:=6) ho h (by omega)
 obtain⟨q6B,e112⟩:=rLn (n:=4) ho h (by omega)
 obtain⟨b22,e22⟩:=rLq (n:=5) ho h (by omega)
 obtain⟨b13,e13⟩:=rLp (n:=5) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:ahI k=>aHn α β (iter 0 4 P)) hz
 simp only[nzg,nzi,nAw,map_zero,map_add,map_mul,map_ofNat,←kSk 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,khN 1 0,←kSk 0,Nat.reduceAdd,kSm,
  rLi 1,Nat.cast_zero,zero_mul,show Nat.choose 4 1=4 by decide,
  show Nat.choose 4 2=6 by decide,
  show Nat.choose 4 3=4 by decide,
  show Nat.choose 4 4=1 by decide,
  show Nat.choose 4 5=0 by decide,
  show Nat.choose 4 6=0 by decide,
  show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply f46 (f45 (n:=2268) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨2*b+(-21)*b1+(-42)*b2+35*q6A+210*b12+49*b3+(-105)*q6B+(-42)*b22+(-126)*b13,?_⟩
 linear_combination 2*e+(-21)*e1+(-42)*e2+35*e111+210*e12+49*e3+(-105)*e112+(-42)*e22+(-126)*e13+35*ecrest
theorem ny6(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:8≤ m)  :
  aGg α^2∣aHn α β (iter 0 5 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=nzJ (n:=7) ho h (by omega)
 obtain⟨b3,e3⟩:=dGr (n:=6) ho h (by omega)
 obtain⟨b22,e22⟩:=rLq (n:=5) ho h (by omega)
 obtain⟨b23,e23⟩:=t6t (n:=5) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,khN 1 0,←kSk 0,Nat.reduceAdd,kSm,
  rLi 1,Nat.cast_zero,zero_mul,show Nat.choose 5 0=1 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
 apply f46 (f45 (n:=756) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨(-1)*b+7*b3+21*b22+(-42)*b23,?_⟩
 linear_combination (-1)*e+7*e3+21*e22+(-42)*e23
theorem nAi(ho:Raw.index H≤6)(h:aGg α^m∣aHn α β H)
  (hm:8≤ m)(hz:crest H=0):
  aGg α^2∣aHn α β (iter 0 6 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=nzJ (n:=8) ho h (by omega)
 obtain⟨b1,e1⟩:=dGp (n:=7) ho h (by omega)
 obtain⟨b2,e2⟩:=dGq (n:=7) ho h (by omega)
 obtain⟨q6A,e111⟩:=rLl (n:=5) ho h (by omega)
 obtain⟨b12,e12⟩:=rLo (n:=6) ho h (by omega)
 obtain⟨b3,e3⟩:=dGr (n:=7) ho h (by omega)
 obtain⟨q6B,e112⟩:=rLn (n:=5) ho h (by omega)
 obtain⟨b22,e22⟩:=rLq (n:=6) ho h (by omega)
 obtain⟨b13,e13⟩:=rLp (n:=6) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:ahI k=>aHn α β (iter 0 5 P)) hz
 simp only[nzg,nzi,nAw,map_zero,map_add,map_mul,map_ofNat,←kSk 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,khN 1 0,←kSk 0,Nat.reduceAdd,kSm,
  rLi 1,Nat.cast_zero,zero_mul,show Nat.choose 5 1=5 by decide,
  show Nat.choose 5 2=10 by decide,
  show Nat.choose 5 3=10 by decide,
  show Nat.choose 5 4=5 by decide,
  show Nat.choose 5 5=1 by decide,
  show Nat.choose 5 6=0 by decide,
  show Nat.choose 6 1=6 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 2=21 by decide,
  show Nat.choose 7 3=35 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply f46 (f45 (n:=504) Dp Dp)
 rw[Nat.cast_ofNat]
 refine⟨1*b+(-6)*b1+(-10)*b2+7*q6A+42*b12+10*b3+(-21)*q6B+(-7)*b22+(-21)*b13,?_⟩
 linear_combination 1*e+(-6)*e1+(-10)*e2+7*e111+42*e12+10*e3+(-21)*e112+(-7)*e22+(-21)*e13+7*ecrest
theorem nCv(h:aGg α^m∣aHn α β H)(hm:7≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤5):
  aGg α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 refine kSn (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=5
 · rw[hj₁]
   exact nAh ho h hm hz
 by_cases hj₂:j=4
 · rw[hj₂]
   exact uEL ho h hm
 exact rLu hr (abG (abG h)) (by omega)
theorem nCw(h:aGg α^m∣aHn α β H)(hm:8≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤6):
  aGg α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=f4Z 3 (f4Z 3 ho)
 refine kSn (β:=β) hr hd Dp ?_
 intro j hj
 by_cases hj₁:j=6
 · rw[hj₁]
   exact nAi ho h hm hz
 by_cases hj₂:j=5
 · rw[hj₂]
   exact ny6 ho h hm
 exact rLu hr (abG (abG h)) (by omega)
end Triple
end aaa.adI
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem uEO(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:bgm.bgp H=2)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree=n)(hl:3≤n)(hr:n≤9)(d:ℕ):
  262144+d*(n+2)≤(∑i,(n-μ i))+altitude d H:=by
 have hn:=nAW ht
 obtain⟨x,hx,he⟩:=(pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>y.degree)
 have hx':x.degree=n:=he.symm.trans hd
 let v:=fun i=>if n≤μ i then 1 else (0:ℕ)
 have hv:262144≤(∑i,(n-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have bound:=aLh (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  next hii=>
   apply aIm.mp _ x
   rw[pow_one]
   exact nCt (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
  rw[pow_zero];exact one_dvd _)
 have he':=Raw.af6 d _ x hx
 rw[hx'] at he'
 have hs:=nC5 hn d
 rw[mul_add,mul_comm d 2]
 omega
end Triple
end aaa.adI
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
theorem Trace.rMP(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (ht:bgm.bgp H=2)
  (hp:∀i,ajj (aSW ρ i) (word ρ fam i) H (μ i))
  (M:ℕ)(hm:7≤M)(hu':M≤8)(hb:H.totalDegree≤M+2)(hd₀:560<D.natDegree):
  (if M=7 then 1286276 else 1446832) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 have short:=τ.short
 by_cases hz:crest H=0
 case neg=>
  have:=τ.uEJ g hh hu hz hp M hu'
  split<;>omega
 let F:=pd 3 (pd 3 H)
 have hd:F.totalDegree≤M:=(hNs 3 (hNs 3 hb)).trans (by omega)
 by_cases hhigh:M-1≤F.totalDegree
 · have hh':=uEO (aTl ρ) IRSProfile.card_index hp hu ht hz
    (show(pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
    (131071+D.natDegree)
   have ha:=sum_le_sum (s:=univ) (fun i _=>Nat.sub_le_sub_right hd (μ i))
   refine le_trans ?_ (hh'.trans (Nat.add_le_add_right ha _))
   have hv:=Nat.mul_le_mul (le_refl (131071+D.natDegree))
    (show M+1≤F.totalDegree+2 by omega)
   rw[Nat.mul_add,mul_comm _ M] at hv
   interval_cases M<;>split<;>omega
 have hl:F.totalDegree≤M-2:=by omega
 have hn:F≠0:=nAW ht
 have hw:Raw.index F≤0:=f4Z 3 (f4Z 3 hu.le)
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.aGa hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.aaR,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (aTn hh.toRich table.toSetup
   (aF7.mpr ⟨hl.trans (by omega:M-2≤251),hw.trans (by decide:0≤109)⟩)
   hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz',hne⟩:=hex
 obtain⟨J,hc,hs⟩:=aTj ρ fam hz'
 have hdeg:=aKZ (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
 let v:=fun i=>if i∈J then μ i-2 else min (μ i-(M-2)) 2
 have hroot (i:I):aGn (aSW ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>
   apply aK1 (hs i hi)
   simpa only[Nat.sub_sub] using abG (abG (hp i).divides)
  have hdiv:aGg (aSW ρ i)^min (μ i-(M-2)) 2∣F:=by
   by_cases h9:M≤μ i
   · rw[min_eq_right (by omega:2≤μ i-(M-2))]
     interval_cases M
     · exact nCv (hp i).divides h9 hu.le hz hl
     exact nCw (hp i).divides h9 hu.le hz hl
   by_cases h8:M-1≤μ i
   · rw[show min (μ i-(M-2)) 2=1 by omega,pow_one]
     exact nCt (hp i).divides (by omega:M-2≤μ i) (by omega) (by omega) hu.le hz hl
   rw[show min (μ i-(M-2)) 2=0 by omega,pow_zero]
   exact one_dvd _
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,aGg,eval_C]
  exact dvd_mul_right _ _
 have hr:=(aLh (J:=univ) (μ:=v) (aTl ρ) hne (fun i _=>hroot i)).trans hdeg
 have hsum:2*262144+(M-4)*178276≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hu':(∑_:I,(2:ℕ))=2*262144:=by simp[IRSProfile.card_index]
  have hj:(∑i:I,if i∈J then M-4 else (0:ℕ))=(M-4)*178276:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[←hu',←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have he:altitude (131071+D.natDegree) F+2*(131071+D.natDegree) ≤
   altitude (131071+D.natDegree) H:=nC5 hn _
 split<;>omega
end aaa.aap
end
end
section
section SpotBalance
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
theorem ny5{F:ahI k}{α β:k}(hr:Raw.index F≤0)
  (h:aGg α^m∣aHn α β F)(j:ℕ):
  aGg α^(m-j)∣aHn α β (iter 0 j F):=by
 induction j generalizing F m with
 | zero=>simpa only[kSm,Nat.sub_zero] using h
 | succ j ih=>
  have step:=aJE 0 h
  rw[f40,gone (i:=1) (lt_of_le_of_lt hr Dp),map_zero,add_zero] at step
  have hh:=ih (f4Z 0 hr) (aHI step)
  rw[Nat.sub_sub,Nat.add_comm 1] at hh
  rw[kSk]
  exact hh
end aaa.aap
end
end SpotBalance
end
end
end
section
section
section SpotBalance
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open aaa.adI.Triple
local notation "pd" => MvPolynomial.pderiv
open adH
variable{F G:ahI k}
structure nCl(H F:ahI k) (n:ℕ):Prop where
 mem:F∈box k 10 0 0
 cost:∀(P:Polynomial k) d,P.natDegree≤d→eval (state P) F≠0 →
   (eval (state P) F).natDegree+n*d≤altitude d H
structure nz1(H F:ahI k) (n w:ℕ):Prop where
 size:F.totalDegree≤12-n
 index:Raw.index F≤w
 height:∀d,F≠0→altitude d F+n*d≤altitude d H
theorem nz1.start(hu:Raw.index H=6)(hb:H.totalDegree≤12):nz1 H H 0 6:=
 ⟨hb,hu.le,fun d _=>by simp⟩
theorem nz1.step(h:nz1 H F n w)(i:Coord):nz1 H (pd i F) (n+1) (w-i.val):=by
 refine⟨(hNs i h.size).trans (by omega),f4Z i h.index,?_⟩
 intro d hn
 have ht:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 have:=aKW i hn d
 rw[Nat.add_mul,one_mul];omega
theorem nz1.base(h:nz1 H F (n+2) 0):nCl H F (n+2):=by
 refine⟨aF7.mpr ⟨h.size.trans (by omega),h.index⟩,?_⟩
 intro P d hp hn
 have hh:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 exact(Nat.add_le_add_right (aKZ hp F) _).trans hh
theorem Trace.nyY(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H=6)
  (hbase:nCl H F b)(hn:F≠0)(M κ n:ℕ)(hn₁:n≤M-κ)
  (drop:∀i,aGg (aSW ρ i)^(min (μ i) M-κ)∣aHn (aSW ρ i) (word ρ fam i) F)
  (extra:∀i, ∀j≤10,aGg (aSW ρ i)^(min (μ i) M-κ-n)∣aHn (aSW ρ i) (word ρ fam i) (iter 0 j F)):
  (M-κ)*178276+(M-κ-n)*83868+b*(131071+D.natDegree) ≤
   (∑i,(M-μ i))+altitude (131071+D.natDegree) H:=by
 obtain⟨hdn,hw⟩:=aF7.mp hbase.mem
 have hb:F.totalDegree ≤251:=by omega
 have hd:¬ H∣F:=by
  intro h
  have:=Raw.aGa hn h
  omega
 obtain⟨table⟩:=g.table
 have hex:∃z∈fam.aaR,eval (state ((fam.g z).map ρ)) F≠0:=by
  by_contra! he
  exact hh.high.not_ge (aTn hh.toRich table.toSetup
   (aF7.mpr ⟨hb,hw.trans (by decide:0≤109)⟩) hd (fun z hz _ _=>he z hz)).le
 obtain⟨z,hz,hne⟩:=hex
 obtain⟨J,hc,hs⟩:=aTj ρ fam hz
 have hdeg:=hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
 let val:=fun i=>min (μ i) M-κ
 let v:=fun i=>if i∈J then val i else val i-n
 have hroot (i:I):aGn (aSW ρ i)^v i∣eval (state ((fam.g z).map ρ)) F:=by
  unfold v
  split
  next hi=>exact aK1 (hs i hi) (drop i)
  have hdiv:aGg (aSW ρ i)^(val i-n)∣F:=by
   refine kSn (β:=word ρ fam i) hw hdn (by omega) ?_
   intro j hj
   exact extra i j hj
  obtain⟨G,hG⟩:=hdiv
  rw[hG,map_mul,map_pow,aGg,eval_C]
  exact dvd_mul_right _ _
 have hr:=(aLh (J:=univ) (μ:=v) (aTl ρ) hne (fun i _=>hroot i)).trans (Nat.le_refl _)
 have hsum:(M-κ)*178276+(M-κ-n)*83868≤(∑i,(M-μ i)) + ∑i,v i:=by
  have hi:(∑_:I,(M-κ-n))=(M-κ-n)*262144:=by simp[IRSProfile.card_index,mul_comm]
  have hj:(∑i:I,if i∈J then min (M-κ) n else (0:ℕ))=min (M-κ) n *178276:=by
   rw[←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
  rw[show(M-κ)*178276+(M-κ-n)*83868=(M-κ-n)*262144+min (M-κ) n*178276 by omega,
   ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold v val;split<;>omega)
 refine(Nat.add_le_add_right hsum _).trans ?_
 rw[Nat.add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _
end aaa.aap
end
end SpotBalance
end
end
