import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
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
 have zn:z≠0:=by intro hc;apply en;rw [←hz,hc,map_zero]
 obtain ⟨W,dw,hw⟩:=pk
 refine ⟨C (C ((z^a)⁻¹*z^b))*W,(natDegree_C_mul_le _ _).trans dw,?_⟩
 intro R _ _ σ x y nil hJ hU he
 have v:=hw R σ x y nil hJ hU he
 rw [←hz,eval₂_C] at v
 rw [pow_zero,one_mul,one_mul,map_mul,see_scalar,map_mul,map_pow,mul_assoc,←v,
  ←map_pow,←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ zn),map_one,one_mul]
private theorem axis (pk:Packed S 0 0 c p) {n:ℕ} (dn:p.natDegree=n) (pos:0<n):
  Axis S 0 0 c 0 n:=by
 have pn:p≠0:=by intro z;rw [z,natDegree_zero] at dn;omega
 exact ⟨⟨1,one_ne_zero,natDegree_one,by simpa using (Packed.const S 1).raise (Nat.zero_le c)⟩,
     ⟨p,pn,by omega,pk⟩⟩
private theorem trim {n:ℕ} (nz:q.coeff n≠0) (p:F[X]):
  ∃ z:F,(p+C z*q).coeff n=0:=by
 exact ⟨-p.coeff n/q.coeff n,by rw [coeff_add,coeff_C_mul,div_mul_cancel₀ _ nz,add_neg_cancel]⟩
private theorem topHit {n:ℕ} (dn:p.natDegree=n) (pos:0<n):p.coeff n≠0:=by
 subst n
 apply leadingCoeff_ne_zero.mpr
 intro z
 rw [z,natDegree_zero] at pos
 omega
private theorem powHit (p:F[X]) (r j:ℕ) (ne:p.coeff r≠0):
  (p^(2^j)).coeff (r*2^j)≠0:=by
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw [eq,sum_pow_char_pow,finsetSum_coeff,Finset.sum_eq_single r]
 ·rw [monomial_pow,coeff_monomial,Finsupp.single_eq_same]
  exact pow_ne_zero _ ne
 ·intro x _ nx
  have dif:x*2^j≠r*2^j:=fun h=>nx (Nat.eq_of_mul_eq_mul_right (by positivity) h)
  rw [monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne dif.symm]
 exact fun h=>False.elim (h (mem_support_iff.mpr ne))
private theorem jbit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  (sp:Sparse h) {j:ℕ} (lo:p.natDegree<j) (ne:S.J.coeff j≠0):∃ k,j=2^k:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 rw [f.ej,←hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero] at ne
 exact sp j (by omega) (left_ne_zero_of_mul ne)
private theorem jhit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {j:ℕ} (lo:p.natDegree<j) (ne:h.coeff j≠0):S.J.coeff j≠0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e
 have zn:z≠0:=by intro hc;apply f.en;rw [←hz,hc,map_zero]
 rw [f.ej,←hz,coeff_add,coeff_mul_C,coeff_eq_zero_of_natDegree_lt lo,add_zero]
 exact mul_ne_zero ne zn
private theorem ubit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) {j:ℕ} (lo:l.natDegree<j) (ne:S.U.coeff j≠0):P∣j:=by
 have lt:(l*S.e^S.ℓ).natDegree<j:=natDegree_mul_le.trans_lt (by rw [natDegree_pow,e];omega)
 rw [f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow] at ne
 obtain ⟨k,hk,_⟩:=support_pow _ _ _ ne
 exact ⟨k,by rw [pow,hk,Nat.mul_comm]⟩
private theorem uhit (f:Frame S P D h l p) (e:S.e.natDegree=0)
  {i:ℕ} (pow:P=2^i) (lo:l.natDegree<3*P) (ne:p.coeff 3≠0):S.U.coeff (3*P)≠0:=by
 have lt:(l*S.e^S.ℓ).natDegree<3*P:=natDegree_mul_le.trans_lt (by rw [natDegree_pow,e];omega)
 rw [f.eu,coeff_add,coeff_eq_zero_of_natDegree_lt lt,zero_add,f.len,pow]
 exact powHit p 3 i ne
/- Both resonant systems admit packed equations of degrees 2048 and
3072. A mixed product yields a third residue class modulo 1024. -/
private theorem make3072 {x y:F[X]} (dy:y.natDegree=4096)
  (dx:x.natDegree=4096) (px:Packed S 0 0 8 x) (py:Packed S 0 0 8 y)
  (sx:∀ j,2048<j→x.coeff j≠0→j=3072∨j=4096)
  (sy:∀ j,2048<j→y.coeff j≠0→j=4096)
  (hit:x.coeff 3072≠0):
  ∃ w:F[X],w.natDegree=3072 ∧ Packed S 0 0 8 w ∧
   ∀ j,2048<j→w.coeff j≠0→j=3072:=by
 obtain ⟨z,cancel⟩:=trim (topHit dy (by decide)) x
 let w:=x+C z*y
 have sp:∀ j,2048<j→w.coeff j≠0→j=3072:=by
  intro j lo nz
  have ne:j≠4096:=by intro h;subst j;exact nz cancel
  by_contra bad
  have zx:x.coeff j=0:=by by_contra h;rcases sx j lo h with k|k <;> omega
  have zy:y.coeff j=0:=by by_contra h;exact ne (sy j lo h)
  apply nz
  rw [show w=x+C z*y from rfl,coeff_add,coeff_C_mul,zx,zy,mul_zero,add_zero]
 refine ⟨w,le_antisymm ?_ ?_,px.add (py.scale z),sp⟩
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra h
  have :=sp j (by omega) h
  omega
 apply le_natDegree_of_ne_zero
 have zy:y.coeff 3072=0:=by by_contra h;have :=sy _ (by decide) h;omega
 unfold w
 rw [coeff_add,coeff_C_mul,zy,mul_zero,add_zero]
 exact hit
private theorem cubetop {x:F[X]} (dx:x.natDegree=2048) (g:ℕ)
  (sx:∀ j,g<j→x.coeff j≠0→j=2048)
  (i:ℕ) (hi:2*g+2048< i) (lo:4096≤ i):
  (x^3).coeff i=(x^2).coeff 4096*x.coeff (i-4096):=by
 rw [pow_succ,coeff_mul,Finset.sum_eq_single (4096,i-4096)]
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
  ∃ w:F[X],Packed S 0 0 16 w ∧ w.natDegree<6144 ∧
   ∀ j,4096<j→j<6144→2*g+2048<j→
    w.coeff j=(x^2).coeff 4096*x.coeff (j-4096):=by
 have dt:(y^2).natDegree=6144:=by norm_num [natDegree_pow,dy]
 obtain ⟨z,cancel⟩:=trim (topHit dt (by decide)) (x^3)
 refine ⟨x^3+C z*y^2, ((px.pow 3).raise (by decide)).add ((py.pow 2).scale z),?_,?_⟩
 ·have bound:(x^3+C z*y^2).natDegree≤6144:=by
   apply (natDegree_add_le _ _).trans
   apply max_le
   ·norm_num [natDegree_pow,dx]
   exact (natDegree_C_mul_le _ _).trans dt.le
  exact lt_of_le_of_ne bound (fun h=>topHit h (by decide) cancel)
 intro i lo hi st
 rw [coeff_add,coeff_C_mul,y2top sy i lo hi.ne,mul_zero,add_zero,cubetop dx g sx i st lo.le]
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
  rw [top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have :=sx _ (by omega) h
   omega
  rw [no,mul_zero]
 apply le_natDegree_of_ne_zero
 rw [top 5632 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num [natDegree_pow,dx]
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
  have xn:x≠0:=by intro h;rw [h,natDegree_zero] at dx;omega
  have yn:y≠0:=by intro h;rw [h,natDegree_zero] at dy;omega
  norm_num [natDegree_mul xn yn,dx,dy]
 obtain ⟨z,cancel⟩:=trim (topHit dt (by decide)) w
 have vanish (i:ℕ) (lo:4096< i) (avoid:i≠5120):(x*y).coeff i=0:=by
  rw [coeff_mul]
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
  rw [coeff_add,coeff_C_mul,vanish j (by omega) eq,mul_zero,add_zero]
  by_cases hi:6144≤j
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [top j (by omega) (by omega) (by omega)]
  have no:x.coeff (j-4096)=0:=by
   by_contra h
   have :=sx _ (by omega) h
   omega
  rw [no,mul_zero]
 apply le_natDegree_of_ne_zero
 rw [coeff_add,coeff_C_mul,vanish 4608 (by decide) (by decide),mul_zero,add_zero,
  top 4608 (by decide) (by decide) (by decide)]
 have d:(x^2).natDegree=4096:=by norm_num [natDegree_pow,dx]
 exact mul_ne_zero (topHit d (by decide)) hit
private theorem grid4608 (u:Axis S 0 0 4 0 2048) (v:Axis S 0 0 8 0 3072)
  (w:Axis S 0 0 16 0 4608) (lim:27≤S.ℓ):Cut S 834:=by
 apply grid u v w 2 4 1 511 27 _ (by decide) lim
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext <;> dsimp only <;> omega
 ·decide
 ·decide
private theorem grid5632 (u:Axis S 0 0 4 0 2048) (v:Axis S 0 0 8 0 3072)
  (w:Axis S 0 0 16 0 5632) (lim:27≤S.ℓ):Cut S 834:=by
 apply grid u v w 2 4 1 511 27 _ (by decide) lim
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext <;> dsimp only <;> omega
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
 have dx:S.J.natDegree=2048:=by rw [f.jd,e,zero_add]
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
  rw [show (512:ℕ)=2^9 by decide,coeff_linear]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have sy:∀ j,2048<j→S.U.coeff j≠0→j=3072:=by
  intro j hj ne
  have b:=le_natDegree_of_ne_zero ne
  have lo: (linear η low8).natDegree≤512:=linear_degree_le η _ 9 (by decide)
  have :=ubit f e (i:=10) (by decide) (by omega) ne
  omega
 exact grid4608 (axis x dx (by decide)) (axis y dy (by decide))
  (secondMix dx dy x y sx hit sy) (by rw [f.len];decide)
theorem cut84 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e:S.e.natDegree=0) (dp:p.natDegree=4) (nz:p.coeff 3≠0):Cut S 1240:=by
 have dx:S.J.natDegree=2048:=by rw [f.jd,e,zero_add]
 have dy:S.U.natDegree=4096:=by have t:=f.top;omega
 have sq:(S.J^2).natDegree=4096:=by norm_num [natDegree_pow,dx]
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
  (by decide) (by rw [f.len];decide)
 ·rintro ⟨i,j,k,z⟩ ⟨i',j',k',z'⟩ eq
  dsimp only at eq
  ext <;> dsimp only <;> omega
 ·decide
 ·decide
theorem cut74 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e:S.e.natDegree=0) (dp:p.natDegree=4) (nz:p.coeff 3≠0):Cut S 834:=by
 have dx:S.U.natDegree=2048:=by have t:=f.top;omega
 have dy:S.J.natDegree=4096:=by rw [f.jd,e,zero_add]
 have sq:(S.U^2).natDegree=4096:=by norm_num [natDegree_pow,dx]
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
  (firstMix dx dv x pv sx hit sv) (by rw [f.len];decide)
end Mixed53
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
