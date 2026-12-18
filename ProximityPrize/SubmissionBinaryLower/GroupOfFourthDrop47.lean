import ProximityPrize.SubmissionBinaryLower.FourthLocal51
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
local notation "K" => BinaryIRSProfile.Field
private theorem caps {t l v D u T e A B:ℤ}
  (b:Caps t l v D u T e) (top:2*T≤ t+l)
  (da:2*A≤ D+2*(l+u)+2*t)
  (db:2*B≤ D+2*(l+u)+2*t-1048576):
  t+e+8*B < 2*(D+2*u) ∧
  t+e+8*B < 4*(D+2*u-2*131620-2*(e+l)) ∧
  t+e+8*B < 4*(2*(D+2*u)-A-4*e) ∧
  11*(t+e+8*B) < 4*(120*(D+2*u)-90*A-64*e) ∧
  13*A+12*B+7*l < 16*(D+2*u)+13*v:=by
 obtain ⟨t0,l0,v0,D0,u0,T0,h,s,y,r⟩:=b
 refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
omit [CharP F 2] [IsAlgClosed F] in
private theorem ldeg (i:K →+* F):(Ndom.map i).natDegree=2097152:=by
 rw [natDegree_map,locator_degree]
omit [CharP F 2] [IsAlgClosed F] in
private theorem map_lin (i:K →+* F) (M:K[X]) (lin:IsLinearized M)
  (n:ℕ) (nz:(M.map i).coeff n≠0): ∃ r:ℕ,n=2^r:=
 lin n (fun he=> nz (by rw [coeff_map,he,map_zero]))
omit [CharP F 2] [IsAlgClosed F] in
private theorem llin (i:K →+* F) (n:ℕ) (nz:(Ndom.map i).coeff n≠0):
  ∃ r:ℕ,n=2^r:=
 map_lin i Ndom (Eq.mp (congrArg IsLinearized subDomPoly_21)
  (subDomPoly_linearized_and_coeff1 21 le_rfl).1) n nz
omit [CharP F 2] [IsAlgClosed F] in
private theorem lower (i:K →+* F) (a E A B:F[X]) (μ:F) (bn:B≠0)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4)
  {t v T D l u:ℤ} (cap:Caps t l v D u T E.natDegree)
  (ad:(a.natDegree:ℤ)≤t) (da:2*(A.natDegree:ℤ)≤ D+2*(l+u)+2*t):
  2*(B.natDegree:ℤ)≤D+2*(l+u)+2*t-1048576:=by
 have ln:Ndom.map i≠0:=by
  intro e
  have:=ldeg i
  rw [e,natDegree_zero] at this
  omega
 have ee:Ndom.map i*B^4=C μ*a*E - A^4:=by rw [pell,add_sub_cancel_left]
 have bd:=(natDegree_sub_le (C μ*a*E) (A^4))
 rw [←ee,natDegree_mul ln (pow_ne_zero _ bn),ldeg,natDegree_pow,natDegree_pow] at bd
 have pc:=natDegree_mul_le (p:=C μ*a) (q:=E)
 have pd:=natDegree_mul_le (p:=C μ) (q:=a)
 rw [natDegree_C] at pd
 obtain ⟨t0,l0,v0,D0,u0,T0,h,s,y,r⟩:=cap
 omega
omit [IsAlgClosed F] in
private theorem cost (i:K →+* F) (a E A B:F[X]) (μ:F)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4)
  {t:ℤ} (ad:(a.natDegree:ℤ)≤t) (k:ℕ):
  4*((hasseD k A B).natDegree:ℤ)≤t+E.natDegree+8*(B.natDegree:ℤ):=by
 have rel:A^(2^(0+2:ℕ))=Ndom.map i*B^(2^(0+2:ℕ))+C μ*a*E:=by
  rw [show 2^(0+2:ℕ)=(4:ℕ) by decide,pell,add_comm (_*B^_),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have cd:=hasseD_degree_cap _ _ _ _ 0 k (llin i) rel
 simp only [pow_zero,one_mul] at cd
 have pc:=natDegree_mul_le (p:=C μ*a) (q:=E)
 have pd:=natDegree_mul_le (p:=C μ) (q:=a)
 rw [natDegree_C] at pd
 omega
omit [CharP F 2] [IsAlgClosed F] in
private theorem sum_bound (P:F[X]) (s:Finset F):
  (∑ x∈s,mult x P)≤(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (sum_multiplicities_le_degree P s))
omit [CharP F 2] in
private theorem sum_exact (P:F[X]) (s:Finset F) (ss:P.roots.toFinset ⊆ s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=> (n:ℤ)) (sum_multiplicities_eq_degree P s ss)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private theorem sum_mark (marked s:Finset F):
  (∑ x∈s,(if x∈marked then 1 else 0:ℤ))≤(marked.card:ℤ):=by
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have ss:(s.filter fun x=> x∈marked) ⊆ marked:=fun x hx=> (Finset.mem_filter.mp hx).2
 have sm':=Finset.card_le_card ss
 omega
omit [CharP F 2] [IsAlgClosed F] in
private theorem site_tri (i:K →+* F) (a E A B:F[X]) (μ:F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4) (x:F):
  min (4*mult x A) (mult x (Ndom.map i)+4*mult x B)≤mult x a+mult x E:=by
 have ln:Ndom.map i≠0:=by
  intro e
  have:=ldeg i
  rw [e,natDegree_zero] at this
  omega
 have cn:=C_ne_zero.mpr mn
 have hh:=(mult_triangle x (mul_ne_zero (mul_ne_zero cn aa) en) (pow_ne_zero 4 an)
  (mul_ne_zero ln (pow_ne_zero 4 bn)) pell).1
 rw [mult_mul x (mul_ne_zero cn aa) en,mult_mul x cn aa,mult_C,zero_add,
  mult_pow x an,mult_mul x ln (pow_ne_zero 4 bn),mult_pow x bn] at hh
 norm_num only [Nat.cast_ofNat] at hh
 exact hh
omit [CharP F 2] [IsAlgClosed F] in
private theorem exact_site53 (i:K →+* F) (a E A B:F[X]) (μ:F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4) (x:F) (node:mult x (Ndom.map i)=1):
  min (4*mult x A) (1+4*mult x B)=mult x a+mult x E:=by
 have ln:Ndom.map i≠0:=by
  intro e
  have:=ldeg i
  rw [e,natDegree_zero] at this
  omega
 have cn:=C_ne_zero.mpr mn
 have hh:=(mult_triangle x (mul_ne_zero (mul_ne_zero cn aa) en) (pow_ne_zero 4 an)
  (mul_ne_zero ln (pow_ne_zero 4 bn)) pell).2
 rw [mult_mul x (mul_ne_zero cn aa) en,mult_mul x cn aa,mult_C,zero_add,
  mult_pow x an,mult_mul x ln (pow_ne_zero 4 bn),mult_pow x bn] at hh
 norm_num only [Nat.cast_ofNat] at hh
 rw [node] at hh
 exact (hh (by omega)).symm
set_option maxHeartbeats 2200000 in
private theorem tripleDrop52 {d h e n l u a r A B y s : ℤ}
  (p : Site d h e n l u a r A B y s)
  (tri : min (4*A) (n+4*B) ≤ a+e)
  (pos : 1≤ B) (tr : 3+u≤ e) (na : n=1) (ag : 1≤ a) :
  16*(d+2*u)+6 ≤ 13*A+12*B := by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩ := p
 subst n
 by_cases dd : 0< d
 ·have c := co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr : 0< u → r=0 := fun h => off h dd
  clear co off out
  rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;>
   rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
   rcases (show l=0 ∨ l=1 by omega) with rfl | rfl <;>
   by_cases big : 9 ≤ A
  all_goals first | omega | (interval_cases A <;> omega)
 ·omega
set_option maxHeartbeats 4500000 in
private theorem tripleDrop53 {d h e n l u a r A B y s : ℤ}
  (p : Site d h e n l u a r A B y s)
  (tri : min (4*A) (n+4*B) ≤ a+e)
  (pos : 1≤ B) (tr : 3+u≤ e) (na : n=1) (ag : 1≤ a)
  (ex:min (4*A) (1+4*B)=a+e) (par:(A+B)%2=0) :
  16*(d+2*u)+13 ≤ 13*A+12*B+7*l := by
 by_cases ll:l=0
 case neg =>
  have h:=tripleDrop52 p tri pos tr na ag
  have:=p.low
  omega
 subst l
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩ := p
 subst n
 by_cases dd : 0< d
 ·have c := co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr : 0< u → r=0 := fun h => off h dd
  clear co off out
  rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;>
   rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
   omega
 ·by_cases big:4≤A
  ·omega
  interval_cases A <;> omega
set_option maxHeartbeats 3900000 in
theorem impossible (i:K →+* F) (δ L O E a A B:F[X]) (μ:F) (marked:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+Ndom.map i*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T≤t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)≤t)
  (upper:2*(A.natDegree:ℤ)≤(δ.natDegree:ℤ)+2*((L.natDegree:ℤ)+O.natDegree)+2*t)
  (mark:marked.card≤131620)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P→ mult x P=1 ∧ 1≤mult x B ∧
   3+mult x O≤mult x E ∧ mult x (Ndom.map i)=1 ∧ 1≤mult x a)
  (sites: ∀ x:F, ∃ h r y:ℤ,
   Site (mult x δ) h (mult x E) (mult x (Ndom.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 have db:=lower i a E A B μ bn pell cap ad upper
 obtain ⟨first,second,fourth,eighth,last⟩:=caps cap top upper db
 let s:=δ.roots.toFinset ∪ O.roots.toFinset ∪ P.roots.toFinset
 have ds:=sum_exact δ s (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
 have os:=sum_exact O s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
 have ps:=sum_exact P s Finset.subset_union_right
 have ls:=sum_bound L s
 have es:=sum_bound E s
 have ms:=sum_mark marked s
 have step1:hasseD 1 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 1
  have su:=sum_bound (hasseD 1 A B) s
  have est (x:F) (_:x∈s):
    mult x δ+2*mult x O≤2*mult x (hasseD 1 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   exact p.first _ (mult_nonneg x _) (hasseD_loss x A B 1 hn)
  have h:=Finset.sum_le_sum est
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ds,os] at h
  omega
 have step2:hasseD 2 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 2
  have su:=sum_bound (hasseD 2 A B) s
  have est (x:F) (_:x∈s):
    mult x δ+2*mult x O-2*(if x∈marked then 1 else 0:ℤ)-2*(mult x E+mult x L)
     ≤ mult x (hasseD 2 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   apply p.second _ (mult_nonneg x _) (hasseD_loss x A B 2 hn)
   exact order_zero x A B an bn 1 (by
    intro j hj
    have:j=0:=by omega
    subst j
    exact step1)
  have h:=Finset.sum_le_sum est
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ds,os] at h
  omega
 have su:=sum_bound A s
 have sv:=sum_bound B s
 have o4 (x:F):mult x B=0→mult x A % 4=0:=by
  refine order_zero x A B an bn 2 ?_
  intro j hj
  rcases (show j=0∨j=1 by omega) with rfl|rfl
  ·exact step1
  ·exact step2
 have step4:hasseD 4 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 4
  have sf:=sum_bound (hasseD 4 A B) s
  have est (x:F) (_:x∈s):
    2*(mult x δ+2*mult x O)-mult x A-4*mult x E≤mult x (hasseD 4 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   exact p.step4 (site_tri i a E A B μ an bn aa en mn pell x) (o4 x) _
    (mult_nonneg x _) (hasseD_loss x A B 4 hn)
  have h:=Finset.sum_le_sum est
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ds,os] at h
  omega
 have o8 (x:F):mult x B=0→mult x A % 8=0:=by
  refine order_zero x A B an bn 3 ?_
  intro j hj
  rcases (show j=0∨j=1∨j=2 by omega) with rfl|rfl|rfl
  ·exact step1
  ·exact step2
  ·exact step4
 have step8:hasseD 8 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 8
  have sf:=sum_bound (hasseD 8 A B) s
  have est (x:F) (_:x∈s):
    120*(mult x δ+2*mult x O)-90*mult x A-64*mult x E≤11*mult x (hasseD 8 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   exact p.step8 (site_tri i a E A B μ an bn aa en mn pell x) (o8 x) _
    (mult_nonneg x _) (hasseD_loss x A B 8 hn)
  have h:=Finset.sum_le_sum est
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ds,os] at h
  omega
 have parity (x:F):(mult x A+mult x B)%2=0:=by
  rw [←mult_mul x an bn]
  apply order_zero x (A*B) 1 (mul_ne_zero an bn) one_ne_zero 1
  ·intro k hk
   have : k=0:=by omega
   subst k
   simp only [pow_zero,hasseD,hasseDeriv_one,derivative_mul,derivative_one,mul_zero,
    one_mul,add_zero] at step1 ⊢
   rw [mul_comm B] at step1
   exact step1
  simp [mult]
 have est (x:F) (_:x∈s):
   16*(mult x δ+2*mult x O)+13*mult x P≤13*mult x A+12*mult x B+7*mult x L:=by
  obtain ⟨h,r,y,p⟩:=sites x
  by_cases ht : 0<mult x P
  ·obtain ⟨hp,hb,he,hn,ha⟩:=triple x ht
   rw [hp,mul_one]
   exact tripleDrop53 p (site_tri i a E A B μ an bn aa en mn pell x) hb he hn ha
    (exact_site53 i a E A B μ an bn aa en mn pell x hn) (parity x)
  have hz:mult x P=0:=by have:=mult_nonneg x P;omega
  rw [hz,mul_zero,add_zero]
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by decide) (mult_nonneg x L)))
  apply p.step16 (site_tri i a E A B μ an bn aa en mn pell x)
  refine order_zero x A B an bn 4 ?_
  intro j hj
  rcases (show j=0∨j=1∨j=2∨j=3 by omega) with rfl|rfl|rfl|rfl
  ·exact step1
  ·exact step2
  ·exact step4
  ·exact step8
 have h:=Finset.sum_le_sum est
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at h
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
