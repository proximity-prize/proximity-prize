import ProximityPrize.SubmissionBinaryLower.Drop54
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
  t+e+8*B<2*(D+2*u) ∧
  t+e+8*B<4*(D+2*u+2*v-(2*e+2*131620)) ∧
  t+e+8*B<4*(2*(D+2*u)-A-4*e) ∧
  t+e+8*B<4*(12*(D+2*u)+20*v-(9*A+13*B+8*e)) ∧
  t+e+8*B<4*(8*(D+2*u)+21*v-(6*A+8*B+8*e)) ∧
  13*A+19*B+3*e<16*(D+2*u)+32*v:=by
 obtain ⟨t0,l0,v0,D0,u0,T0,h,s,y,r⟩:=b
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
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
set_option maxHeartbeats 5700000 in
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
  (triple:∀x:F,0<mult x P→ mult x P=1∧1≤mult x B ∧
   3+mult x O≤mult x E∧mult x (Ndom.map i)=1∧1≤mult x a)
  (sites: ∀ x:F,∃ h r y:ℤ,
   Site (mult x δ) h (mult x E) (mult x (Ndom.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 have db:=lower i a E A B μ bn pell cap ad upper
 obtain ⟨first,second,fourth,eighth,next16,last⟩:=caps cap top upper db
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
 have tri (x:F):Site.Triple54 (mult x B) (mult x O) (mult x E) (mult x (Ndom.map i)) (mult x a) (mult x P) :=
  (mult_nonneg x P).eq_or_lt.imp Eq.symm (triple x)
 have su:=sum_bound A s
 have sv:=sum_bound B s
 have step2:hasseD 2 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 2
  have sf:=sum_bound (hasseD 2 A B) s
  have est (x:F) (_:x∈s):
    mult x δ+2*mult x O+2*mult x P≤2*mult x E+2*(if x∈marked then 1 else 0:ℤ)+mult x (hasseD 2 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   apply p.drop2 (site_tri i a E A B μ an bn aa en mn pell x) (tri x) _ _ (mult_nonneg x _) (hasseD_loss x A B 2 hn)
   refine order_zero x A B an bn 1 ?_
   intro j hj
   have:j=0:=by omega
   subst j
   exact step1
  have h:=Finset.sum_le_sum est
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at h
  omega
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
 have step8:hasseD 8 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 8
  have sf:=sum_bound (hasseD 8 A B) s
  have est (x:F) (_:x∈s):
    12*(mult x δ+2*mult x O)+20*mult x P≤9*mult x A+13*mult x B+8*mult x E+mult x (hasseD 8 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   apply p.drop8 (site_tri i a E A B μ an bn aa en mn pell x) (tri x) _ _ (mult_nonneg x _) (hasseD_loss x A B 8 hn)
   refine order_zero x A B an bn 3 ?_
   intro j hj
   rcases (show j=0∨j=1∨j=2 by omega) with rfl|rfl|rfl
   ·exact step1
   ·exact step2
   ·exact step4
  have h:=Finset.sum_le_sum est
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at h
  omega
 have step16:hasseD 16 A B=0:=by
  by_contra hn
  have bd:=cost i a E A B μ pell ad 16
  have sf:=sum_bound (hasseD 16 A B) s
  have est (x:F) (_:x∈s):
    8*(mult x δ+2*mult x O)+21*mult x P≤6*mult x A+8*mult x B+8*mult x E+mult x (hasseD 16 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   apply p.drop16 (site_tri i a E A B μ an bn aa en mn pell x) (tri x) _ _ (mult_nonneg x _) (hasseD_loss x A B 16 hn)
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
 have est (x:F) (_:x∈s):
   16*(mult x δ+2*mult x O)+32*mult x P≤13*mult x A+19*mult x B+3*mult x E:=by
  obtain ⟨h,r,y,p⟩:=sites x
  exact p.drop32 (site_tri i a E A B μ an bn aa en mn pell x) (tri x) (difference54 x A B an bn step1 step2 step4 step8 step16)
 have h:=Finset.sum_le_sum est
 simp only [Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at h
 omega
