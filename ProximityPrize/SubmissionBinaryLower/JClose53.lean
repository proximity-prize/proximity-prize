import ProximityPrize.SubmissionBinaryLower.CubicLayer67
import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.JointInject67
import ProximityPrize.SubmissionBinaryLower.JointSixteen65
import ProximityPrize.SubmissionBinaryLower.JLayer65
import ProximityPrize.SubmissionBinaryLower.JointLayer64
import ProximityPrize.SubmissionBinaryLower.JAffine53
import ProximityPrize.SubmissionBinaryLower.JMass52
set_option linter.all false


set_option Elab.async false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Mixed53
variable {F:Type} [Field F] [CharP F 2] {S:Source F}
variable {a b c P D:ℕ} {p q h l:F[X]}
private theorem plain (pk:Packed S a b c p) (e:S.e.natDegree=0) (en:S.e≠0):
  Packed S 0 0 c p:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply en;rw[←hz,hc,map_zero]
 obtain ⟨W,dw,hw⟩:=pk
 refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have v:=hw R σ x y nil hJ hU he
 rw[←hz,eval₂_C] at v
 rw[pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,←v,
  ←map_pow,←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]
private theorem axis (pk:Packed S 0 0 c p) {n:ℕ} (dn:p.natDegree=n) (pos:0<n):
  Axis S 0 0 c 0 n:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at dn;omega
 exact ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,pn,by omega,pk⟩⟩
private theorem trim {n:ℕ} (nz:q.coeff n≠0) (p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact ⟨-p.coeff n/q.coeff n,by rw[coeff_add,coeff_C_mul,div_mul_cancel₀ _ nz,add_neg_cancel]⟩
private theorem topHit {n:ℕ} (dn:p.natDegree=n) (pos:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw[z,natDegree_zero] at pos
 omega
private theorem powHit (p:F[X]) (r j:ℕ) (ne:p.coeff r≠0):
  (p^(2^j)).coeff (r*2^j)≠0:=by
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[eq,sum_pow_char_pow,finsetSum_coeff,Finset.sum_eq_single r]
 ·rw[monomial_pow,coeff_monomial,Finsupp.single_eq_same]
  exact pow_ne_zero _ ne
 ·intro x _ nx
  have dif:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne dif.symm]
 exact fun h=>False.elim (h (mem_support_iff.mpr ne))
private theorem jbit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  (sp:Sparse h) {j:ℕ} (lo:p.natDegree<j) (ne:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw[f.ej,←hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero] at ne
 exact sp j (by omega) (left_ne_zero_of_mul ne)
private theorem jhit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {j:ℕ} (lo:p.natDegree<j) (ne:h.coeff j≠0):S.J.coeff j≠0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 rw[f.ej,←hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero]
 exact mul_ne_zero ne zn
private theorem ubit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) {j:ℕ} (lo:l.natDegree<j) (ne:S.U.coeff j≠0):P∣j:=by
 have lt:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow] at ne
 obtain ⟨k,hk,_⟩:=support_pow _ _ _ ne
 exact ⟨k,by rw[pow,hk,Nat.mul_comm]⟩
private theorem uhit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) (lo:l.natDegree<3*P) (ne:p.coeff 3≠0):S.U.coeff (3*P)≠0:=by
 have lt:(l*S.e^S.ℓ).natDegree<3*P:=natDegree_mul_le.trans_lt (by rw[natDegree_pow,e];omega)
 rw[f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow]
 exact powHit p 3 i ne
private theorem make3072 {x y:F[X]} (dy:y.natDegree=4096)
  (dx:x.natDegree=4096) (px:Packed S 0 0 8 x) (py:Packed S 0 0 8 y)
  (sx:∀ j,2048<j→x.coeff j≠0→j=3072∨j=4096)
  (sy:∀ j,2048<j→y.coeff j≠0→j=4096)
  (hit:x.coeff 3072≠0):
  ∃ w:F[X],w.natDegree=3072∧Packed S 0 0 8 w ∧
   ∀ j,2048<j→w.coeff j≠0→j=3072:=by
 obtain ⟨z,cancel⟩:=trim (topHit dy (by decide)) x
 let w:=x+C z*y
 have sp:∀ j,2048<j→w.coeff j≠0→j=3072:=by
  intro j lo nz
  have ne:j≠4096:=by intro h;subst j;exact nz cancel
  by_contra bad
  have zx:x.coeff j=0:=by by_contra h;rcases sx j lo h with k|k<;>omega
  have zy:y.coeff j=0:=by by_contra h;exact ne (sy j lo h)
  apply nz
  rw[show w=x+C z*y from rfl,coeff_add,coeff_C_mul,zx,zy,mul_zero,add_zero]
 refine ⟨w,le_antisymm ?_ ?_,px.add (py.scale z),sp⟩
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra h
  have :=sp j (by omega) h
  omega
 apply le_natDegree_of_ne_zero
 have zy:y.coeff 3072=0:=by by_contra h;have :=sy _ (by decide) h;omega
 unfold w
 rw[coeff_add,coeff_C_mul,zy,mul_zero,add_zero]
 exact hit
private theorem cubetop {x:F[X]} (dx:x.natDegree=2048) (g:ℕ)
  (sx:∀ j,g<j→x.coeff j≠0→j=2048)
  (i:ℕ) (hi:2*g+2048< i) (lo:4096≤ i):
  (x^3).coeff i=(x^2).coeff 4096*x.coeff (i-4096):=by
 rw[pow_succ,coeff_mul,Finset.sum_eq_single (4096,i-4096)]
 ·rintro ⟨j,k⟩ mem ne
  have eq:j+k=i:=Finset.mem_antidiagonal.mp mem
  change (x^2).coeff j*x.coeff k=0
  by_contra hn
  have xk:k≤x.natDegree:=le_natDegree_of_ne_zero (right_ne_zero_of_mul hn)
  obtain ⟨u,hu,nu⟩:=support_pow x 1 j (left_ne_zero_of_mul hn)
  have top:=sx u (by omega) nu
  exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
 exact fun h=>False.elim (h (Finset.mem_antidiagonal.mpr (by dsimp;omega)))
private theorem y2top {y:F[X]} (sy:∀ j,2048<j→y.coeff j≠0→j=3072)
  (i:ℕ) (hi:4096< i) (ne:i≠6144):(y^2).coeff i=0:=by
 by_contra hn
 obtain ⟨k,hk,nk⟩:=support_pow y 1 i hn
 have :=sy k (by omega) nk
 omega
private theorem front {x y:F[X]} (dx:x.natDegree=2048) (dy:y.natDegree=3072)
  (sy:∀ j,2048<j→y.coeff j≠0→j=3072)
  (px:Packed S 0 0 4 x) (py:Packed S 0 0 8 y) (g:ℕ)
  (sx:∀ j,g<j→x.coeff j≠0→j=2048):
  ∃ w:F[X],Packed S 0 0 16 w∧w.natDegree<6144 ∧
   ∀ j,4096<j→j<6144→2*g+2048<j→
    w.coeff j=(x^2).coeff 4096*x.coeff (j-4096):=by
 have dt:(y^2).natDegree=6144:=by norm_num[natDegree_pow,dy]
 obtain ⟨z,cancel⟩:=trim (topHit dt (by decide)) (x^3)
 refine ⟨x^3+C z*y^2,((px.pow 3).raise (by decide)).add ((py.pow 2).scale z),?_,?_⟩
 ·have bound:(x^3+C z*y^2).natDegree≤6144:=by
   apply (natDegree_add_le _ _).trans
   apply max_le
   ·norm_num[natDegree_pow,dx]
   exact (natDegree_C_mul_le _ _).trans dt.le
  exact lt_of_le_of_ne bound (fun h=>topHit h (by decide) cancel)
 intro i lo hi st
 rw[coeff_add,coeff_C_mul,y2top sy i lo hi.ne,mul_zero,add_zero,cubetop dx g sx i st lo.le]
private theorem firstMix {x y:F[X]} (dx:x.natDegree=2048) (dy:y.natDegree=3072)
  (px:Packed S 0 0 4 x) (py:Packed S 0 0 8 y)
  (sx:∀ j,1536<j→x.coeff j≠0→j=2048) (hit:x.coeff 1536≠0)
  (sy:∀ j,2048<j→y.coeff j≠0→j=3072):
  Axis S 0 0 16 0 5632:=by
 obtain ⟨w,pw,dw,top⟩:=front dx dy sy px py 1536 sx
 apply axis pw _ (by decide)
 apply le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases high:6144≤j
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw[top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have :=sx _ (by omega) h
   omega
  rw[no,mul_zero]
 apply le_natDegree_of_ne_zero
 rw[top 5632 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 exact mul_ne_zero (topHit d (by decide)) hit
private theorem secondMix {x y:F[X]} (dx:x.natDegree=2048) (dy:y.natDegree=3072)
  (px:Packed S 0 0 4 x) (py:Packed S 0 0 8 y)
  (sx:∀ j,512<j→x.coeff j≠0→j=1024∨j=2048) (hit:x.coeff 512≠0)
  (sy:∀ j,2048<j→y.coeff j≠0→j=3072):
  Axis S 0 0 16 0 4608:=by
 have sx':∀ j,1024<j→x.coeff j≠0→j=2048:=by
  intro j lo nz
  exact (sx j (by omega) nz).resolve_left (by omega)
 obtain ⟨w,pw,dw,top⟩:=front dx dy sy px py 1024 sx'
 have dt:(x*y).natDegree=5120:=by
  have xn:x≠0:=by intro h;rw[h,natDegree_zero] at dx;omega
  have yn:y≠0:=by intro h;rw[h,natDegree_zero] at dy;omega
  norm_num[natDegree_mul xn yn,dx,dy]
 obtain ⟨z,cancel⟩:=trim (topHit dt (by decide)) w
 have vanish (i:ℕ) (lo:4096< i) (avoid:i≠5120):(x*y).coeff i=0:=by
  rw[coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ mem
  have e:a+b=i:=Finset.mem_antidiagonal.mp mem
  change x.coeff a*y.coeff b=0
  by_contra hn
  have xa:x.coeff a≠0:=left_ne_zero_of_mul hn
  have yb:y.coeff b≠0:=right_ne_zero_of_mul hn
  have da:=le_natDegree_of_ne_zero xa
  have db:=le_natDegree_of_ne_zero yb
  have :=sx' a (by omega) xa
  have :=sy b (by omega) yb
  omega
 have pk:Packed S 0 0 16 (w+C z*(x*y)):=pw.add (((px.mul py).scale z).raise (by decide))
 apply axis pk _ (by decide)
 apply le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases eq:j=5120
  ·subst j;exact cancel
  rw[coeff_add,coeff_C_mul,vanish j (by omega) eq,mul_zero,add_zero]
  by_cases hi:6144≤j
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw[top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have :=sx _ (by omega) h
   omega
  rw[no,mul_zero]
 apply le_natDegree_of_ne_zero
 rw[coeff_add,coeff_C_mul,vanish 4608 (by decide) (by decide),mul_zero,add_zero,
  top 4608 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 exact mul_ne_zero (topHit d (by decide)) hit
private theorem grid4608 (u:Axis S 0 0 4 0 2048) (v:Axis S 0 0 8 0 3072)
  (w:Axis S 0 0 16 0 4608) (lim:27≤S.ℓ):Cut S 834:=by
 apply grid u v w 2 4 1 511 27 _ (by decide) lim
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
private theorem grid5632 (u:Axis S 0 0 4 0 2048) (v:Axis S 0 0 8 0 3072)
  (w:Axis S 0 0 16 0 5632) (lim:27≤S.ℓ):Cut S 834:=by
 apply grid u v w 2 4 1 511 27 _ (by decide) lim
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
private theorem powerWindow (j:ℕ) (le:j≤4096) (lo:512<j) (e:∃ k,j=2^k):
  j=1024∨j=2048∨j=4096:=by
 by_cases a:j<1024
 ·exact False.elim (power_gap 9 j lo a e)
 by_cases b:j=1024
 ·exact .inl b
 by_cases c:j<2048
 ·exact False.elim (power_gap 10 j (by omega) c e)
 by_cases d:j=2048
 ·exact .inr (.inl d)
 by_cases z:j=4096
 ·exact .inr (.inr z)
 exact False.elim (power_gap 11 j (by omega) (by omega) e)
private theorem bitSquare (dx:p.natDegree=2048)
  (sp:∀ j,1024<j→p.coeff j≠0→j=2048) :
  ∀ j,2048<j→(p^2).coeff j≠0→j=4096:=by
 intro j lo nz
 obtain ⟨k,hk,nk⟩:=support_pow p 1 j nz
 have :=sp _ (by omega) nk
 omega
theorem cut83 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e:S.e.natDegree=0) (dp:p.natDegree=3):Cut S 834:=by
 have dx:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have dy:S.U.natDegree=3072:=by
  have t:=f.top
  omega
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=4) (by omega)
 have x:=plain pack e f.en
 have y:Packed S 0 0 8 S.U:=(plain pu e f.en).raise (by decide)
 have sx:∀ j,512<j→S.J.coeff j≠0→j=1024∨j=2048:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (sparse_linear η high8) (by omega) ne
  have :=powerWindow j (by omega) hj h
  omega
 have hit:S.J.coeff 512≠0:=by
  apply jhit f e (by omega)
  rw[show (512:ℕ)=2^9 by decide,coeff_linear]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have sy:∀ j,2048<j→S.U.coeff j≠0→j=3072:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have lo: (linear η low8).natDegree≤512:=linear_degree_le η _ 9 (by decide)
  have :=ubit f e (i:=10) (by decide) (by omega) ne
  omega
 exact grid4608 (axis x dx (by decide)) (axis y dy (by decide))
  (secondMix dx dy x y sx hit sy) (by rw[f.len];decide)
theorem cut84 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e:S.e.natDegree=0) (dp:p.natDegree=4) (nz:p.coeff 3≠0):Cut S 1240:=by
 have dx:S.J.natDegree=2048:=by rw[f.jd,e,zero_add]
 have dy:S.U.natDegree=4096:=by have t:=f.top;omega
 have sq:(S.J^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=4) (by omega)
 have x:=plain pack e f.en
 have y:Packed S 0 0 8 S.U:=(plain pu e f.en).raise (by decide)
 have sx:∀ j,1024<j→S.J.coeff j≠0→j=2048:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (sparse_linear η high8) (by omega) ne
  have :=powerWindow j (by omega) (by omega) h
  omega
 have lo:(linear η low8).natDegree≤512:=linear_degree_le η _ 9 (by decide)
 have sy:∀ j,2048<j→S.U.coeff j≠0→j=3072∨j=4096:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have :=ubit f e (i:=10) (by decide) (by omega) ne
  omega
 have hit:S.U.coeff 3072≠0:=uhit f e (i:=10) (by decide) (by omega) nz
 obtain ⟨v,dv,pv,_⟩:=make3072 sq dy y (x.pow 2) sy (bitSquare dx sx) hit
 apply grid (axis x dx (by decide)) (axis pv dv (by decide)) (flat S) 2 6 0 1023 19 _
  (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,z⟩ ⟨i',j',k',z'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem cut74 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0) (dp:p.natDegree=4) (nz:p.coeff 3≠0):Cut S 834:=by
 have dx:S.U.natDegree=2048:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw[f.jd,e,zero_add]
 have sq:(S.U^2).natDegree=4096:=by norm_num[natDegree_pow,dx]
 obtain ⟨pack,_,pu,_⟩:=f.pack (c:=8) (by omega)
 have x:Packed S 0 0 4 S.U:=(plain pu e f.en).raise (by decide)
 have y:=plain pack e f.en
 have sy:∀ j,2048<j→S.J.coeff j≠0→j=4096:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have h:=jbit f e (sparse_linear η high7) (by omega) ne
  have :=powerWindow j (by omega) (by omega) h
  omega
 have lo:(linear η low7).natDegree≤256:=linear_degree_le η _ 8 (by decide)
 have sx:∀ j,1536<j→S.U.coeff j≠0→j=2048:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have :=ubit f e (i:=9) (by decide) (by omega) ne
  omega
 have hit:S.U.coeff 1536≠0:=uhit f e (i:=9) (by decide) (by omega) nz
 have sxx:∀ j,2048<j→(S.U^2).coeff j≠0→j=3072∨j=4096:=by
  intro j hj ne
  obtain ⟨k,hk,nk⟩:=support_pow S.U 1 j ne
  have b:=le_natDegree_of_ne_zero nk
  have :=ubit f e (i:=9) (by decide) (by omega) nk
  omega
 have hit2:(S.U^2).coeff 3072≠0:=powHit S.U 1536 1 hit
 obtain ⟨v,dv,pv,sv⟩:=make3072 dy sq (x.pow 2) y sxx sy hit2
 exact grid5632 (axis x dx (by decide)) (axis pv dv (by decide))
  (firstMix dx dv x pv sx hit sv) (by rw[f.len];decide)
end Mixed53
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace Uniform53
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
theorem relax {u v:ℕ} (h:Cut S u) (le:u≤v):Cut S v:=by
 obtain ⟨r,pos,g,gn,d,w⟩:=h
 exact ⟨r,pos,g,gn,d.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)),w⟩
private theorem separate64 (y:ℕ) (lo:2816≤y) (dy:256∣y) (a:y≠4096) (b:y≠8192) :
  Function.Injective (fun z:Fin (1+1) × Fin (16+1) × Fin (0+1) × Fin (255+1) =>
   z.1.val*8192+z.2.1.val*y+z.2.2.1.val*0+z.2.2.2.val):=by
 have aux (i j i' j' x x':ℕ) (li:i≤1) (lxx:x≤255) (lx:x'≤255)
   (h:i*8192+j*y+x=i'*8192+j'*y+x') (li':i'≤1):j≤j':=by
  by_contra! ne
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le ne.le
  rw[hv,add_mul] at h
  have sm:v≤2:=by
   by_contra! bad
   have bound:3*2816≤v*y:=Nat.mul_le_mul bad lo
   omega
  have big:1≤v:=by omega
  interval_cases v<;>omega
 rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
 simp only[Nat.mul_zero,add_zero] at eq
 have jj:=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
 have jj':=aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
 rw[le_antisymm jj jj'] at eq
 ext<;>dsimp only<;>omega
private theorem special6a (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0) (dy:S.U.natDegree=4096):Cut S 2650:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+4096:=by omega
 have cc:0+max 0 p.natDegree≤16:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=4096) (by omega) cc
 obtain ⟨V,lo,rg,w⟩:=step6 η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 31 2 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 6 1 0 255 13 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem special6b (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (e:S.e.natDegree=0) (dy:S.U.natDegree=8192):Cut S 5200:=by
 have t:=f.top
 have dt:S.U.natDegree=256*S.e.natDegree+8192:=by omega
 have cc:0+max 0 p.natDegree≤32:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=8192) (by omega) cc
 obtain ⟨V,lo,rg,w⟩:=step6big η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 63 2 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 6 1 0 255 12 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem first64 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:2688≤S.U.natDegree) (hi:S.U.natDegree≤3072):
  Cut S (2*S.U.natDegree/3):=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (Pole53.at6_9344 η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 have cc:0+max 0 p.natDegree≤12:=by omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 ·exact separate64 _ (by omega) (by omega) (by omega) (by omega)
 ·omega
 ·decide
theorem price6a (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:3200≤S.U.natDegree) (hi:S.U.natDegree≤9344):
  Cut S ((8319+164*S.U.natDegree)/256):=by
 by_cases ep:0<S.e.natDegree
 ·exact Pole53.at6_9344 η f ep hi
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 by_cases a:S.U.natDegree=4096
 ·exact relax (special6a η f e a) (by omega)
 by_cases b:S.U.natDegree=8192
 ·exact relax (special6b η f e b) (by omega)
 have cc:0+max 0 p.natDegree≤37:=by omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 ·exact separate64 _ (by omega) (by omega) a b
 ·omega
 ·decide
theorem price6b (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  (lo:9472≤S.U.natDegree) (hi:S.U.natDegree≤10880):
  Cut S ((8319+S.U.natDegree)/3):=by
 by_cases ep:0<S.e.natDegree
 ·simpa using Pole53.at6_10880 η f ep hi
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 have cc:0+max 0 p.natDegree≤42:=by omega
 obtain ⟨u,v⟩:=f.axes e (T:=S.U.natDegree) (by omega) cc
 apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw[f.len];decide)
 ·exact separate64 _ (by omega) (by omega) (by omega) (by omega)
 ·omega
 ·decide
private theorem special7 (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0) (dy:S.U.natDegree=4096):Cut S 2108:=by
 have t:=f.top
 have dt:S.U.natDegree=512*S.e.natDegree+4096:=by omega
 have cc:0+max 0 p.natDegree≤8:=by omega
 obtain ⟨_,v⟩:=f.axes e (T:=4096) (by omega) cc
 obtain ⟨V,lo,rg,w⟩:=step7_4096 η f e cc (by omega) dt
 by_cases small:V<256
 ·apply grid v w (flat S) 1 1 0 63 3 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
 apply grid v w (flat S) 15 1 0 255 31 _ (by decide) (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hj:j.val=0∨j.val=1:=by omega
  have hj':j'.val=0∨j'.val=1:=by omega
  rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
   simp only[hj,hj'] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem price7a (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (hi:S.U.natDegree≤768):Cut S 278:=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (Pole53.at7_6400 η f ep (by omega)) (by omega)
 have t:=f.top
 exact relax (Affine53.rank72 η f (by omega) (by omega)) (by decide)
theorem price7b (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (lo:1024≤S.U.natDegree) (hi:S.U.natDegree≤3840):
  Cut S ((S.U.natDegree-160)/2):=by
 by_cases ep:0<S.e.natDegree
 ·exact relax (Pole53.at7_6400 η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by omega
 have t:=f.top
 by_cases dp:p.natDegree≤2
 ·exact relax (Affine53.rank72 η f e dp) (by omega)
 by_cases d:p.natDegree=4
 ·by_cases miss:p.coeff 3=0
  ·exact relax (Affine53.rank74 η f e d.le miss) (by omega)
  exact relax (Mixed53.cut74 η f e d miss) (by omega)
 by_cases d3:p.natDegree=3
 ·obtain ⟨u,v⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
  apply grid u v (flat S) 6 7 0 255 52 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d5:p.natDegree=5
 ·obtain ⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
  apply grid u v (flat S) 2 6 0 255 20 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d6:p.natDegree=6
 ·obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
  apply grid u v (flat S) 2 5 0 255 17 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d7:p.natDegree=7
 ·obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
  apply grid u v (flat S) 2 4 0 255 14 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 omega
theorem price7c (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (lo:4096≤S.U.natDegree) (hi:S.U.natDegree≤6144):
  Cut S ((S.U.natDegree+120-128*S.e.natDegree)/2):=by
 have t:=f.top
 by_cases ep:0<S.e.natDegree
 ·exact relax (Pole53.at7_6400 η f ep (by omega)) (by omega)
 have e:S.e.natDegree=0:=by omega
 by_cases a:S.U.natDegree=4096
 ·exact relax (special7 η f e a) (by omega)
 by_cases d9:p.natDegree=9
 ·obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d10:p.natDegree=10
 ·obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d11:p.natDegree=11
 ·obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
  apply grid u v (flat S) 2 1 0 127 5 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 by_cases d12:p.natDegree=12
 ·obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
  apply grid u v (flat S) 2 2 0 255 8 _ (by decide) (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   ext<;>dsimp only<;>omega
  ·omega
  ·decide
 omega
end Uniform53
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
theorem jointDirect53 (G U:K[X]) (sites:Finset L):Mass G U sites≤(U.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((U.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[extended_polynomial_order,extended_polynomial_order]
  split<;>omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) sites).trans natDegree_map_le
private theorem fine64 (J U:K[X]) (j:ℕ) (jn:J≠0) (ys:U.Separable)
  (sites:Finset L):Mass (J^(2^j)) U sites≤(J.natDegree:ℤ):=by
 unfold Mass
 apply le_trans (b:=∑ x∈sites,(((J.map jK).rootMultiplicity x):ℤ))
 ·apply Finset.sum_le_sum
  intro x _
  rw[extended_polynomial_order,extended_polynomial_order]
  split
  ·next pos =>
    have pos':0<((J ^ (2^j)).map jK).rootMultiplicity x:=by omega
    have jn':J.map jK≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr jn
    have hr:(((J ^ (2^j)).map jK).eval x)=0 :=
     (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
      (pow_ne_zero _ jn))).mp pos'
    rw[Polynomial.map_pow,eval_pow] at hr
    have jz:(J.map jK).eval x=0:=by
     by_contra ne
     exact (pow_ne_zero _ ne) hr
    have jp:0<(J.map jK).rootMultiplicity x:=(rootMultiplicity_pos jn').mpr jz
    have yp:=rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
    omega
  omega
 exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=J.map jK) sites).trans natDegree_map_le
structure Joint53 (H z y m:ℤ):Prop where
 direct:m≤y
 fine2048:2048≤H→2048*m≤524288+z
 fine256:256≤H→256*m≤524288+z
 fine:128≤H→128*m≤524288+z
 band66:H=32→y≤5504 ∨ 7424<y ∨ (5568≤y∧640*m≤2097152+261*y)
 layer32:H=32→y≤7040 ∨ 32768≤y ∨ 20*m≤11*y
 layer64:H=64→y≤2560 ∨ 32768≤y ∨ (20*m≤11*y ∧ (y≤9344 ∨ 25*m≤13*y))
 rev32:H=32→18624≤y→19200≤y ∨ 3*m≤16834+y
 p32:H=32→(64≤y∧y≤12736∧1152*m≤8388608+164*y)∨(12800≤y∧y≤14016∧896*m≤6291456+149*y)∨
  (14080≤y∧y≤15104∧640*m≤4194304+138*y)∨(15168≤y∧y≤15744∧384*m≤2097152+131*y)∨
  (15808≤y∧y≤18560∧3*m≤16819+y)∨18624≤y
 p64:H=64→(128≤y∧y≤3072)∨(3200≤y∧y≤9344∧256*m≤8319+164*y)∨
  (9472≤y∧y≤10880∧3*m≤8319+y)∨11008≤y
 p128:H=128→(256≤y∧y≤768∧m≤278∧(y=256→m≤1))∨(1024≤y∧y≤3840∧2*m+160≤y)∨
  (4096≤y∧y≤6144∧2*m+z≤y+120)∨6400≤y
 p256:H=256→(y=512∧m≤1)∨(y=1024∧m≤64)∨(y=1536∧m≤172)∨
  (2048≤y∧y≤2560∧m≤266)∨(3072≤y∧y≤3584∧m≤834)∨(4096≤y∧y≤4608∧m≤1240)∨5120≤y
 p512:H=512→(y=1024∧m≤1)∨(y=2048∧m≤128)∨(y=3072∧m≤205)∨
  (y=4096∧2*m+z≤2048)∨5120≤y
 p1024:H=1024→(y=2048∧z=0∧m≤1)∨4096≤y
 pow:1024<H→2048≤H
 layer16:H=16→y≤18560 ∨ 31000≤y ∨ 4*m≤3*y
 joint16:H=16→31000≤y ∨ 320*m≤2097152+133*y
 cubic67:H=32→y≤3200 ∨ 7040<y ∨ 896*m≤2097152+391*y
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem pow_joint53 (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem joint53 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Joint53 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 have cap:=caps A B j J e jn en gd ed num sites
 refine ⟨jointDirect53 _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cap.level1024,cap.pow,?_,?_,?_⟩
 ·intro large
  rw[gd]
  have ys:U.Separable:=alphaY_separable (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:2048≤(2^j:ℕ):=by exact_mod_cast large
  have c:2048*J.natDegree≤524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=alphaY_separable (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:256≤(2^j:ℕ):=by exact_mod_cast large
  have c:256*J.natDegree≤524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro large
  rw[gd]
  have ys:U.Separable:=alphaY_separable (c:=C A.eta) B.coprime
  have b:=fine64 J U j jn ys sites
  have hi:128≤(2^j:ℕ):=by exact_mod_cast large
  have c:128*J.natDegree≤524288+B.den.natDegree:=by
   rw[←num]
   exact Nat.mul_le_mul_right _ hi
  omega
 ·intro hh
  have hp:j=5:=pow_joint53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤5504
  ·left;omega
  right
  by_cases tl:7424<S.U.natDegree
  ·left;omega
  right
  refine ⟨by omega,?_⟩
  let c:=S.U.natDegree/128
  let M:=(16384+5*c+2*S.U.natDegree)/5
  have u:=f.first65 (by omega) (by omega) (5*c) 2 c 5 M (by unfold c;omega) rfl
    (by unfold c;omega) (by unfold c;omega) (by unfold M;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound M u
  unfold M c at pay
  omega
 ·intro hh
  have hp:j=5:=pow_joint53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤7040
  ·left;omega
  right
  by_cases sm2:S.U.natDegree≤8384
  ·right
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let M:=(16709+2*S.U.natDegree)/5
   have u0:=f.first65 (by omega) sm2 325 2 65 5 M (by decide) rfl (by decide)
     (by omega) (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by decide)
   let B0:=(17304+67*S.U.natDegree)/127
   have u1:=f.layer64 sep hd u0 65 920 67 127 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have pay:=bound B0 u1
   unfold B0 at pay
   omega
  have sm:¬S.U.natDegree≤8384:=sm2
  by_cases far:32768≤S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
  by_cases ub8832:S.U.natDegree≤8832
  ·let M:=(16384+207+S.U.natDegree)/3
   have cut:=f.splitCut63 hd 1 69 207 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16485+103*S.U.natDegree)/124
   have u1:=f.layer64 sep hd u0 69 101 103 124 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(17681+67*S.U.natDegree)/128
   have u2:=f.layer64 sep hd u1 69 1297 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases ub15744:S.U.natDegree≤15744
  ·let M:=(16384+369+S.U.natDegree)/3
   have cut:=f.splitCut63 hd 1 123 369 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
   have u0:=f.witness cut
   let B0:=(16687+84*S.U.natDegree)/121
   have u1:=f.layer64 sep hd u0 123 303 84 121 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   let B1:=(18946+67*S.U.natDegree)/128
   have u2:=f.layer64 sep hd u1 123 2562 67 128 B1 (by omega)
    (by unfold B0;omega) (by unfold B1;omega) (by decide) (by decide)
    (by unfold B1;omega) (by decide)
   have v:=bound _ u2
   unfold B1 at v
   omega
  by_cases ub18560:S.U.natDegree≤18560
  ·have u0:=f.witness (Narrow52.price32 emb f (by omega) (by omega))
   let B0:=(21316+65*S.U.natDegree)/128
   have u1:=f.layer64 sep hd u0 145 4932 65 128 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(16384+768+S.U.natDegree)/3
  have cut:=f.splitCut63 hd 1 256 768 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(23082+66*S.U.natDegree)/128
  have u1:=f.layer64 sep hd u0 256 6698 66 128 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh
  have hp:j=6:=pow_joint53 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,sep,dz,bound⟩:=prepareFresh64 A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤2560
  ·left;omega
  right
  by_cases far:32768≤S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high6).natDegree=8192:=linear_degree emb high6 13 (by decide) (by decide +kernel)
  by_cases ub3072:S.U.natDegree≤3072
  ·have u0:=f.witness (Uniform53.first64 emb f (by omega) (by omega))
   let B0:=(9087+129*S.U.natDegree)/256
   have u1:=f.layer64 sep hd u0 12 895 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub9344:S.U.natDegree≤9344
  ·have u0:=f.witness (Uniform53.price6a emb f (by omega) (by omega))
   let B0:=(9258+132*S.U.natDegree)/256
   have u1:=f.layer64 sep hd u0 36 1066 132 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  by_cases ub10880:S.U.natDegree≤10880
  ·have u0:=f.witness (Uniform53.price6b emb f (by omega) (by omega))
   let B0:=(11349+129*S.U.natDegree)/256
   have u1:=f.layer64 sep hd u0 42 3157 129 256 B0 (by omega)
    (by omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
   have v:=bound _ u1
   unfold B0 at v
   omega
  let M:=(8192+384+S.U.natDegree)/3
  have cut:=f.splitCut63 hd 1 128 384 3 M (by omega) (.inr ⟨by omega,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have u0:=f.witness cut
  let B0:=(12671+131*S.U.natDegree)/256
  have u1:=f.layer64 sep hd u0 128 4479 131 256 B0 (by omega)
   (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
   (by unfold B0;omega) (by decide)
  have v:=bound _ u1
  unfold B0 at v
  omega
 ·intro hh lo
  have hp:j=5:=pow_joint53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases hi:19200≤S.U.natDegree
  ·left;omega
  right
  have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
  let M:=(16834+S.U.natDegree)/3
  have cut:=f.splitCut63 hd 1 150 450 3 M (by omega) (.inr ⟨by decide,by omega⟩)
   (by decide) (by decide) (by unfold M;omega) (by decide)
  have v:=bound _ (f.witness cut)
  unfold M at v
  omega
 ·intro hh
  have hp:j=5:=pow_joint53 _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=32*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases l12736:S.U.natDegree≤12736
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(65536+S.U.natDegree+36*c)/9
   have cut:=f.rectCut53 hd 4 c (36*c) 9 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l14016:S.U.natDegree≤14016
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(49152+S.U.natDegree+21*c)/7
   have cut:=f.rectCut53 hd 3 c (21*c) 7 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15104:S.U.natDegree≤15104
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(32768+S.U.natDegree+10*c)/5
   have cut:=f.rectCut53 hd 2 c (10*c) 5 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l15744:S.U.natDegree≤15744
  ·left
   have hd:(linear emb high5).natDegree=16384:=linear_degree emb high5 14 (by decide) (by decide +kernel)
   let c:=S.U.natDegree/128
   let M:=(16384+S.U.natDegree+3*c)/3
   have cut:=f.rectCut53 hd 1 c (3*c) 3 M
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
    (by decide) (by decide) (by unfold M;omega) (by omega)
   have v:=bound _ (f.witness cut)
   unfold M c at v
   omega
  right
  by_cases l18560:S.U.natDegree≤18560
  ·left
   have v:=bound _ (f.witness (Narrow52.price32 emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=6:=pow_joint53 _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (linear_degree emb low6 7 (by decide) (by decide +kernel)) split6
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=64*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  by_cases l3072:S.U.natDegree≤3072
  ·left
   omega
  right
  by_cases l9344:S.U.natDegree≤9344
  ·left
   have v:=bound _ (f.witness (Uniform53.price6a emb f (by omega) (by omega)))
   omega
  right
  by_cases l10880:S.U.natDegree≤10880
  ·left
   have v:=bound _ (f.witness (Uniform53.price6b emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=7:=pow_joint53 _ 7 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e jn en gd ed num sites low7 high7 4096
   (by decide) (linear_degree emb low7 8 (by decide) (by decide +kernel)) split7
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=128*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases l768:S.U.natDegree≤768
  ·left
   have v:=bound _ (f.witness (Uniform53.price7a emb f (by omega)))
   have v1:S.U.natDegree=256 → Mass (A.secondG B) U sites≤1:=by
    intro hy
    have vb:=bound _ (f.single (by omega) (by omega) (inject7 _))
    omega
   omega
  right
  by_cases l3840:S.U.natDegree≤3840
  ·left
   have v:=bound _ (f.witness (Uniform53.price7b emb f (by omega) (by omega)))
   omega
  right
  by_cases l6144:S.U.natDegree≤6144
  ·left
   have v:=bound _ (f.witness (Uniform53.price7c emb f (by omega) (by omega)))
   omega
  right
  omega
 ·intro hh
  have hp:j=8:=pow_joint53 _ 8 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e jn en gd ed num sites low8 high8 2048
   (by decide) (linear_degree emb low8 9 (by decide) (by decide +kernel)) split8
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=256*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*a.natDegree):=f.top
  by_cases l512:S.U.natDegree≤512
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (inject8 _))
   omega
  right
  by_cases l1024:S.U.natDegree≤1024
  ·left
   have v:=bound _ (f.witness (Affine53.rank81sharp emb f (by omega) (by omega)))
   omega
  right
  by_cases l1536:S.U.natDegree≤1536
  ·left
   have v:=bound _ (f.witness (Pole53.at8_2560 emb f (by omega) (by omega)))
   omega
  right
  by_cases l2560:S.U.natDegree≤2560
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at8_2560 emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (Affine53.rank82 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3584:S.U.natDegree≤3584
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at8_5120 emb f ep (by omega)))
    omega
   have v:=bound _ (f.witness (Mixed53.cut83 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4608:S.U.natDegree≤4608
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at8_5120 emb f ep (by omega)))
    omega
   by_cases miss:a.coeff 3=0
   ·have v:=bound _ (f.witness (Affine53.rank84 emb f (by omega) (by omega) miss))
    omega
   have v:=bound _ (f.witness (Mixed53.cut84 emb f (by omega) (by omega) miss))
   omega
  right
  omega
 ·intro hh
  have hp:j=9:=pow_joint53 _ 9 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e jn en gd ed num sites low9 high9 1024
   (by decide) (linear_degree emb low9 10 (by decide) (by decide +kernel)) split9
  change S.U.natDegree=U.natDegree at dy
  change B.den.natDegree=512*S.e.natDegree at dz
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*a.natDegree):=f.top
  by_cases l1024:S.U.natDegree≤1024
  ·left
   have v:=bound _ (f.single (by omega) (by omega) (inject9 _))
   omega
  right
  by_cases l2048:S.U.natDegree≤2048
  ·left
   have v:=bound _ (f.witness (Affine53.rank91 emb f (by omega) (by omega)))
   omega
  right
  by_cases l3072:S.U.natDegree≤3072
  ·left
   have v:=bound _ (f.witness (Pole53.at9_4096 emb f (by omega) (by omega)))
   omega
  right
  by_cases l4096:S.U.natDegree≤4096
  ·left
   by_cases ep:0<S.e.natDegree
   ·have v:=bound _ (f.witness (Pole53.at9_4096 emb f ep (by omega)))
    omega
   have jd:=f.jd
   have small:Cut S 1024:=by
    refine ⟨1,by decide,S.J,f.jn,by omega,?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw[pow_one] at nil
    rw[nil,add_zero]
    exact hJ
   have v:=bound _ (f.witness small)
   omega
  right
  omega
 ·intro eq
  have h:j=4:=pow_joint53 _ 4 eq
  subst j
  have old:=middleSixteen65 A B J e jn en gd ed num sites
  have fresh:=joint16_67 A B J e jn en gd ed num sites
  change (U.natDegree:ℤ)≤18560 ∨ 27000≤(U.natDegree:ℤ) ∨
   4*Mass (A.secondG B) U sites≤3*(U.natDegree:ℤ) at old
  change 31000≤(U.natDegree:ℤ) ∨
   320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ) at fresh
  omega

 ·intro eq
  have h:j=4:=pow_joint53 _ 4 eq
  subst j
  exact joint16_67 A B J e jn en gd ed num sites
 ·intro eq
  have h:j=5:=pow_joint53 _ 5 eq
  subst j
  obtain ⟨S,a,f,dy,_,_,bound⟩:=prepareFresh64 A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤3200
  ·left;omega
  right
  by_cases big:7040<S.U.natDegree
  ·left;omega
  right
  let c:=S.U.natDegree/128
  have cc:c≤55:=by unfold c;omega
  have mid:max S.e.natDegree a.natDegree≤c:=by unfold c;omega
  let M:=(16384+7*c+3*S.U.natDegree)/7
  have small:=f.cubic67 (by omega) (by omega) (7*c) 3 c 7 M (by omega) rfl cc mid
    (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  have pay:=bound M small
  unfold M c at pay
  omega
