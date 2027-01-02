import ProximityPrize.SubmissionBinaryLower.FlatSmall81
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2] [IsAlgClosed F]
private theorem hzConst (η:BF64 →+* F) {a b c d f g e p:F[X]}
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(bz:b=0)(fn:f≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a b c d f g≠0)(prim:bil a b c d f g)
 (top:808≤max p.natDegree e.natDegree)(dp:p.natDegree≤1247)(de:e.natDegree≤1202)(eg:600<e.natDegree)
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32))):derivative (a^2*linear η aph+a*d)=0:=by
 let l:=linear η anF
 let y:=linear η akR
 let h:=linear η aph
 let N:=a^32*l^2+b^32*l+c^32
 let T:=d^32*l^2+f^32*l+g^32
 have nn:N≠0:=fun eq=>an ((u5Y (unt η) a b c).2.2.2.2 eq).1
 change p*N=e*(y*N+T) at high
 obtain⟨M,mx⟩:=XA.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,high⟩)
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 have dl:∀x:F,(derivative l).eval x≠0:=by
  obtain⟨r,nr,eq⟩:=u1v η
  intro x;unfold l;rw[eq,eval_C];exact nr
 have db:b.natDegree≤53:=by simp[bz]
 obtain⟨_,bound⟩:=ihj da db dc dd df dg dn prim dl mn
   ⟨e,by rw[mul_comm M];exact mx⟩ ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have sq (z:F[X]):derivative (z^2)=0:=by rw[pow_two,derivative_mul,mul_comm z,CharTwo.add_self_eq_zero]
 have pow (z:F[X]):derivative (z^32)=0:=by rw[show (32:ℕ)=16*2 from rfl,pow_mul,sq]
 have zero:derivative (e*M)=0:=by
  rw[←mx];unfold N;rw[bz,zero_pow (by decide:(32:ℕ)≠0),zero_mul,add_zero,map_add,derivative_mul,pow,sq,pow];ring
 have ed:e∣a^2*h+a*d:=by
  have ep:e∣(a*h+d)*p^2:=by
   refine ⟨-(b*p*h+c*e*h+f*p+g*e),?_⟩
   unfold h;linear_combination low
  have ed:=XA.pow_right.dvd_of_dvd_mul_right ep
  rw[show a^2*h+a*d=a*(a*h+d) by ring]
  exact dvd_mul_of_dvd_right ed a
 have hit:e∣M*derivative (a^2*h+a*d):=by
  obtain⟨k,ek⟩:=ed
  refine ⟨M*derivative k-k*derivative M,?_⟩
  rw[ek,derivative_mul];rw[derivative_mul] at zero
  linear_combination k*zero
 have small:(derivative (a^2*h+a*d)).natDegree≤106:=by
  unfold h;rw[map_add,derivative_mul,sq,zero_mul,zero_add,u0G]
  apply (natDegree_add_le _ _).trans
  have u:=natDegree_derivative_le (a*d)
  have v:=natDegree_mul_le (p:=a) (q:=d)
  have j:=natDegree_mul_le (p:=a^2) (q:=C (η (Gg aph 0)))
  rw[natDegree_pow,natDegree_C] at j
  omega
 change derivative (a^2*h+a*d)=0
 by_contra ne
 have :=natDegree_le_of_dvd hit (mul_ne_zero mn ne)
 have z:=natDegree_mul_le (p:=M) (q:=derivative (a^2*h+a*d))
 omega
namespace RankFlat81
open uoI
private lemma aUJ(i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private lemma cTU[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=cTU i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private def proj (i:ℕ) (p:F[X]) := (root i p).choose^64
private lemma proj_spec (i:ℕ) (p:F[X]):residue 64 i p=Polynomial.X^i*proj i p:=(root i p).choose_spec.1
private lemma proj_bd (i:ℕ) (p:F[X]):(proj i p).natDegree≤p.natDegree:=by
 unfold proj;rw[natDegree_pow]
 exact (root i p).choose_spec.2
private lemma proj_add (i:ℕ) (p q:F[X]):proj i (p+q)=proj i p+proj i q:=by
 apply mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F)))
 rw[mul_add,←proj_spec,←proj_spec,←proj_spec,residue_add]
private lemma proj_mul (i:ℕ) (p q:F[X]):proj i (p*q^64)=proj i p*q^64:=by
 apply mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=F)))
 rw[←mul_assoc,←proj_spec,←proj_spec,aUJ]
private lemma proj_ne {p:F[X]} (n:p≠0):proj (p.natDegree%64) p ≠ 0:=by
 intro z
 have h:=proj_spec (p.natDegree%64) p
 rw[z,mul_zero] at h
 have h':=congrArg (fun r:F[X] => r.coeff p.natDegree) h
 simp only [coeff_residue,if_true,coeff_natDegree,coeff_zero] at h'
 exact leadingCoeff_ne_zero.mpr n h'
private structure Op (b:F[X]) where
 f:F[X]→F[X]
 add:∀ x y, f (x+y)=f x+f y
 mul:∀ x y, f (x*y^64)=f x*y^64
 kill:f b=0
 cert:∀ x,∃ u v:F[X], u≠0 ∧ f x=x*u^64+b*v^64
 cost:∀ x,(f x).natDegree≤x.natDegree+b.natDegree
 aao:∀ x,(f x).natDegree≤max (x.natDegree+64*(b.natDegree/64)) (b.natDegree+64*(x.natDegree/64))
private def pivot (b:F[X]):Op b:=by
 classical
 by_cases bn:b=0
 ·refine ⟨id,fun _ _=>rfl,fun _ _=>rfl,bn,?_,fun x=>Nat.le_add_right _ _,?_⟩
  ·intro x;exact ⟨1,0,one_ne_zero,by simp⟩
  intro x;exact (Nat.le_add_right _ _).trans (le_max_left _ _)
 let i:=b.natDegree%64
 refine ⟨fun x=>x*proj i b+b*proj i x,?_,?_,CharTwo.add_self_eq_zero _,?_,?_,?_⟩
 ·intro x y;rw[proj_add];ring
 ·intro x y;rw[proj_mul];ring
 ·intro x
  exact ⟨(root i b).choose,(root i x).choose,fun z=>proj_ne bn (by unfold proj;rw[z,zero_pow (by decide)]),rfl⟩
 ·intro x
  apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add le_rfl (proj_bd i b)))
    (natDegree_mul_le.trans (by rw[add_comm x.natDegree];exact Nat.add_le_add le_rfl (proj_bd i x)))
 ·intro x
  have k (y:F[X]):(proj i y).natDegree≤64*(y.natDegree/64):=by
   have d:=proj_bd i y
   unfold proj at d ⊢
   rw[natDegree_pow] at d ⊢
   omega
  exact (natDegree_add_le _ _).trans (max_le_max (natDegree_mul_le.trans (Nat.add_le_add le_rfl (k b)))
    (natDegree_mul_le.trans (Nat.add_le_add le_rfl (k x))))

private def Span (D E G x:F[X]):Prop:=∃ a b c:F[X],x=D*a^64+E*b^64+G*c^64
private lemma combine {D E G x y:F[X]} (h:Span D E G x) (k:Span D E G y) (u v:F[X]):
 Span D E G (x*u^64+y*v^64):=by
 obtain ⟨a,b,c,rfl⟩:=h
 obtain ⟨d,e,f,rfl⟩:=k
 refine ⟨a*u+d*v,b*u+e*v,c*u+f*v,?_⟩
 simp only [show (64:ℕ)=2^6 from rfl,add_pow_char_pow _ _ 2,mul_pow]
 ring
private lemma stays {D E G x y:F[X]} (h:Span D E G x) (k:Span D E G y) (P:Op y):
 Span D E G (P.f x):=by
 obtain ⟨u,v,_,eq⟩:=P.cert x
 rw[eq];exact combine h k _ _
private lemma back {D E G x y:F[X]} (k:Span D E G y) (P:Op y)
 (h:∃ u:F[X],u≠0 ∧ Span D E G (P.f x*u^64)):
 ∃ u:F[X],u≠0 ∧ Span D E G (x*u^64):=by
 obtain ⟨r,n,hr⟩:=h
 obtain ⟨u,v,un,eq⟩:=P.cert x
 refine ⟨u*r,mul_ne_zero un n,?_⟩
 convert combine hr k 1 (v*r) using 1
 rw[eq,one_pow,mul_one,mul_pow,mul_pow,add_mul,add_assoc,mul_assoc y,CharTwo.add_self_eq_zero,add_zero,mul_assoc]
private lemma eliminate (V D E G c d f g:F[X]) (cn:c≠0)
 (dd:D.natDegree≤117)(de:E.natDegree≤85)(dg:G.natDegree≤53)
 (small:(V*c^64+D*d^64+E*f^64+G*g^64).natDegree+352≤64*c.natDegree):
 ∃u:F[X],u≠0 ∧ Span D E G (V*u^64):=by
 let P:=pivot G
 let Q:=pivot (P.f E)
 let R:=pivot (Q.f (P.f D))
 have ge:(P.f E).natDegree≤117:=by have:=P.aao E;omega
 have gd:(P.f D).natDegree≤117:=by have:=P.aao D;omega
 have ed:(Q.f (P.f D)).natDegree≤181:=by have:=Q.aao (P.f D);omega
 have cost (x:F[X]):(R.f (Q.f (P.f x))).natDegree≤x.natDegree+351:=by
  have m:=P.cost x
  have h:=Q.cost (P.f x)
  have r:=R.cost (Q.f (P.f x))
  omega
 have z:R.f (Q.f (P.f V))=0:=by
  have m:=cost (V*c^64+D*d^64+E*f^64+G*g^64)
  rw[P.add,P.mul G,P.kill,zero_mul,add_zero,P.add,P.mul E,P.add,P.mul,P.mul,
    Q.add,Q.mul (P.f E),Q.kill,zero_mul,add_zero,Q.add,Q.mul,Q.mul,
    R.add,R.mul (Q.f (P.f D)),R.kill,zero_mul,add_zero,R.mul] at m
  by_contra nv
  rw[natDegree_mul nv (pow_ne_zero _ cn),natDegree_pow] at m
  omega
 have hd:Span D E G D:=⟨1,0,0,by simp⟩
 have he:Span D E G E:=⟨0,1,0,by simp⟩
 have hg:Span D E G G:=⟨0,0,1,by simp⟩
 apply back hg P
 apply back (stays he hg P) Q
 apply back (stays (stays hd hg P) (stays he hg P) Q) R
 exact ⟨1,one_ne_zero,0,0,0,by simp[z]⟩

private lemma clearRoot {a V l:F[X]} (an:a≠0) (da:a.natDegree≤53)
 (dl:∀x:F,(derivative l).eval x≠0)
 (u d f g:F[X])(un:u≠0)
 (eq:V*u^64=a*(d^32*l^2+f^32*l+g^32)^2):
 ∃D E G:F[X],V=a*(D^32*l^2+E^32*l+G^32)^2:=by
 induction h:u.natDegree using Nat.strong_induction_on generalizing u d f g with
 | ind k ih =>
  by_cases z:u.natDegree=0
  ·obtain ⟨x,ex⟩:=natDegree_eq_zero.mp z
   have xn:x≠0:=C_ne_zero.mp (ex.symm ▸ un)
   have ux:u*C x⁻¹=1:=by rw[←ex,←map_mul,mul_inv_cancel₀ xn,map_one]
   refine ⟨d*C x⁻¹,f*C x⁻¹,g*C x⁻¹,?_⟩
   have hh:V=V*u^64*(C x⁻¹)^64:=by rw[mul_assoc,←mul_pow,ux,one_pow,mul_one]
   rw[hh,eq,mul_pow,mul_pow,mul_pow];ring
  obtain ⟨x,xu⟩:=IsAlgClosed.exists_root u (by
   rw[degree_eq_natDegree un];exact_mod_cast z)
  let m:=Polynomial.X-C x
  have mn:m≠0:=X_sub_C_ne_zero x
  obtain ⟨r,er⟩:=dvd_iff_isRoot.mpr xu
  change u=m*r at er
  have rn:r≠0:=by intro no;rw[er,no,mul_zero] at un;contradiction
  let W:=d^32*l^2+f^32*l+g^32
  have dv:m^3∣W:=by
   by_cases zero:W=0
   ·rw[zero];exact dvd_zero _
   have ma:rootMultiplicity x a≤53:=by
    have h:=natDegree_le_of_dvd (pow_rootMultiplicity_dvd a x) an
    rw[natDegree_pow,natDegree_X_sub_C] at h;omega
   have EV:m^64∣a*W^2:=by
    change m^64∣a*(d^32*l^2+f^32*l+g^32)^2
    rw[←eq,er,mul_pow];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
   have bd:64≤rootMultiplicity x (a*W^2):=
    (le_rootMultiplicity_iff (mul_ne_zero an (pow_ne_zero _ zero))).mpr EV
   rw[rootMultiplicity_mul (mul_ne_zero an (pow_ne_zero _ zero)),pow_two,
    rootMultiplicity_mul (mul_ne_zero zero zero)] at bd
   exact (le_rootMultiplicity_iff zero).mp (by omega)
  obtain ⟨dx,fx,gx⟩:=b1T (dl x) dv
  obtain ⟨D,ed⟩:=dvd_iff_isRoot.mpr (show IsRoot d x from dx)
  obtain ⟨E,ef⟩:=dvd_iff_isRoot.mpr (show IsRoot f x from fx)
  obtain ⟨G,eg⟩:=dvd_iff_isRoot.mpr (show IsRoot g x from gx)
  have step:r.natDegree<k:=by
   rw[er,natDegree_mul mn rn] at h
   unfold m at h;rw[natDegree_X_sub_C] at h;omega
  have eq':V*r^64=a*(D^32*l^2+E^32*l+G^32)^2:=by
   apply mul_left_cancel₀ (pow_ne_zero 64 mn)
   change d=m*D at ed
   change f=m*E at ef
   change g=m*G at eg
   have fac (n:F[X]): (n*D)^32*l^2+(n*E)^32*l+(n*G)^32=n^32*(D^32*l^2+E^32*l+G^32):=by rw[mul_pow,mul_pow,mul_pow];ring
   rw[er,ed,ef,eg,fac,mul_pow m r,mul_pow,←pow_mul] at eq
   rw[mul_left_comm (m^64) V, mul_left_comm (m^64) a];exact eq
  exact ih r.natDegree step r D E G rn eq' rfl
theorem extract {a c d f g l y:F[X]}(s:Shape l y)
 (dl:∀x:F,(derivative l).eval x≠0)
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(an:a≠0)
 (aIp:a.natDegree+8≤c.natDegree)
 (small: let Q:=(a*y^2+c)*(a^32*l^2+c^32)^2+a*(d^32*l^2+f^32*l+g^32)^2
         Q=0 ∨ Q.natDegree+1600≤64*c.natDegree):
 ∃(A B:F)(R w:F[X]), R.natDegree≤1 ∧ w=y+C A*l^2+C B*l+R^32 ∧ c=a*w^2:=by
 let V:=a*y^2+c
 let D:=a*l^4
 let E:=a*l^2
 let P:=V*c^64+D*d^64+E*f^64+a*g^64
 let Q:=V*(a^32*l^2+c^32)^2+a*(d^32*l^2+f^32*l+g^32)^2
 change Q=0 ∨ Q.natDegree+1600≤64*c.natDegree at small
 have qlow:Q.natDegree+352≤64*c.natDegree:=by
  rcases small with z|z
  ·rw[z,natDegree_zero];omega
  omega
 have dv:V.natDegree≤85:=by
  apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_mul_le.trans (by rw[natDegree_pow,s.dy];omega)) (by omega)
 have dd:D.natDegree≤117:=natDegree_mul_le.trans (by rw[natDegree_pow,s.dl];omega)
 have de:E.natDegree≤85:=natDegree_mul_le.trans (by rw[natDegree_pow,s.dl];omega)
 have smallP:P.natDegree+352≤64*c.natDegree:=by
  have qeq:P=Q-V*a^64*l^4:=by
   unfold P Q D E
   rw[CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq]
   ring
  have d0:(V*a^64*l^4).natDegree≤V.natDegree+64*a.natDegree+64:=by
   apply natDegree_mul_le.trans
   apply Nat.add_le_add
   ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
   rw[natDegree_pow,s.dl]
  rw[qeq]
  have m:=natDegree_sub_le Q (V*a^64*l^4)
  omega
 have cn:c≠0:=by intro z;rw[z,natDegree_zero] at aIp;omega
 obtain ⟨u,un,d₀,f₀,g₀,eq⟩:=eliminate V D E a c d f g cn dd de da smallP
 have rep:V*u^64=a*(d₀^32*l^2+f₀^32*l+g₀^32)^2:=by
  rw[eq,CharTwo.add_sq,CharTwo.add_sq]
  unfold D E;ring
 obtain ⟨m,n,o,rel⟩:=clearRoot an da dl u d₀ f₀ g₀ un rep
 let W:=m^32*l^2+n^32*l+o^32
 have dw:W.natDegree≤26:=by
  by_cases z:W=0
  ·simp[z]
  change V=a*W^2 at rel
  have ev:=natDegree_mul an (pow_ne_zero 2 z)
  have bv:V.natDegree≤max (a.natDegree+32) c.natDegree:=
    (natDegree_add_le _ _).trans (max_le_max (natDegree_mul_le.trans (by rw[natDegree_pow,s.dy])) le_rfl)
  rw[rel,ev,natDegree_pow] at bv;omega
 obtain ⟨_,d1,d2,d3,_⟩:=u5Y s m n o
 change 32*m.natDegree≤W.natDegree at d1
 change 32*n.natDegree≤W.natDegree at d2
 change 32*o.natDegree≤W.natDegree+32 at d3
 obtain ⟨A,hA⟩:=natDegree_eq_zero.mp (show m.natDegree=0 by omega)
 obtain ⟨B,hB⟩:=natDegree_eq_zero.mp (show n.natDegree=0 by omega)
 refine ⟨A^32,B^32,o,y+W,by omega,?_,?_⟩
 ·rw[map_pow,map_pow,hA,hB];unfold W;ring
 rw[CharTwo.add_sq,mul_add,←show V=a*W^2 from rel]
 unfold V;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
end RankFlat81
theorem flatStopConditional81
 (flatLarge81:∀ (η:BF64 →+* F) {a c d f g e p:F[X]}
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(fn:f≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a 0 c d f g≠0)(prim:bil a 0 c d f g)
 (top:808≤max p.natDegree e.natDegree)(dp:p.natDegree≤1247)(de:e.natDegree≤1202)(eg:600<e.natDegree)
 (low:(a*p^2+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32)))
 (aIp:a.natDegree+8≤c.natDegree)
 (der:derivative (a^2*linear η aph+a*d)=0)
 (A B:F) (R w:F[X]) (r1:R.natDegree≤1)
 (eq:w=linear η akR+C A*(linear η anF)^2+C B*linear η anF+R^32)
 (ce:c=a*w^2) , False)
(η:BF64 →+* F) {a b c d f g e p:F[X]}
 (da:a.natDegree≤53)(dc:c.natDegree≤53)(dd:d.natDegree≤53)(df:f.natDegree≤53)(dg:g.natDegree≤53)
 (an:a≠0)(bz:b=0)(fn:f≠0)(en:e≠0)(XA:IsCoprime e p)(dn:A67.baf a b c d f g≠0)(prim:bil a b c d f g)
 (top:808≤max p.natDegree e.natDegree)(dp:p.natDegree≤1247)(de:e.natDegree≤1202)(eg:600<e.natDegree)
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32))):False:=by
 have der:=hzConst η da dc dd df dg an bz fn en XA dn prim top dp de eg low high
 subst b
 simp only [zero_mul,add_zero,zero_pow (by decide:(32:ℕ)≠0)] at low high
 obtain ⟨aIp,ne,sm⟩:=flatSmall81 η da dc dd df dg an fn en XA dn prim top dp de eg low high
 have dl:∀x:F,(derivative (linear η anF)).eval x≠0:=by
  obtain⟨r,nr,eq⟩:=u1v η
  intro x;rw[eq,eval_C];exact nr
 rw[ne,←mul_assoc 2 32,show (2:ℕ)*32=64 by decide] at sm
 obtain ⟨A,B,R,w,r1,eq,ce⟩:=RankFlat81.extract (d:=d) (f:=f) (g:=g) (unt η) dl da dc an aIp sm
 exact flatLarge81 η da dc dd df dg an fn en XA dn prim top dp de eg low high aIp der A B R w r1 eq ce
