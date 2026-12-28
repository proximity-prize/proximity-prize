import ProximityPrize.SubmissionBinaryLower.FourthMass73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4400
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
local notation "K" => BinaryIRSProfile.Field
omit [CharP F 2] [IsAlgClosed F] in
private theorem sum_bound (P:F[X]) (s:Finset F):
  (∑ x∈s,mult x P)<=(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (uj9 P s))
omit [CharP F 2] in
private theorem sum_exact (P:F[X]) (s:Finset F) (ss:P.roots.toFinset ⊆ s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=> (n:ℤ)) (ujo P s ss)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private theorem sum_mark (marked s:Finset F):
  (∑ x∈s,(if x∈marked then 1 else 0:ℤ))<=(marked.card:ℤ):=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have ss:(s.filter fun x=> x∈marked) ⊆ marked:=fun x hx=> (Finset.mem_filter.mp hx).2
 have sm':=Finset.card_le_card ss
 omega
set_option maxHeartbeats 1950000 in
theorem zmM (M:F[X]) (δ L O E a A B:F[X]) (μ:F) (marked:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (lin:∀n,(M).coeff n≠0-> ∃r:ℕ,n=2^r) (one:(M).coeff 1≠0)
  (pell:C μ*a*E=A^4+M*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.kPC t L.natDegree marked.card v)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P->mult x P=1/\1<=mult x B/\
   3+mult x O<=mult x E/\2*mult x a+2*mult x O<=mult x E/\mult x (M)=1/\1<=mult x a)
  (sites: ∀ x:F,∃ h r y:ℤ,
   Site (mult x δ) h (mult x E) (mult x (M)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 let s:=δ.roots.toFinset ∪ O.roots.toFinset ∪ P.roots.toFinset
 have ds:=sum_exact δ s (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
 have os:=sum_exact O s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
 have ps:=sum_exact P s Finset.subset_union_right
 have es:=sum_bound E s
 have ms:=sum_mark marked s
 have su:=sum_bound A s
 have ls:=sum_bound L s
 have tr (x:F):Site.u3k75 (mult x B) (mult x O) (mult x E) (mult x (M)) (mult x a) (mult x P):=
  (kYt x P).eq_or_lt.imp Eq.symm (triple x)
 have domAux (x:F) (_:x∈s):(mult x δ+2*mult x O)<=mult x A:=by
  obtain ⟨h,r,y,p⟩:=sites x
  exact p.dom73
 have dom:=Finset.sum_le_sum domAux
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at dom
 have remAux (x:F) (_:x∈s):5*(mult x δ+2*mult x O)+12*mult x P<=4*mult x A+4*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
  obtain ⟨h,r,y,p⟩:=sites x
  exact p.rem73 (tr x).to_u3k
 have rem:=Finset.sum_le_sum remAux
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at rem
 obtain ⟨small,nw,nk,final⟩:=Jet73.gate cap top upper mark (Int.natCast_nonneg _)
  (dom.trans su) (by linarith only [rem,es,ms,ls,su])
 let R:=C μ*a*E
 have ma:=mul_ne_zero (C_ne_zero.mpr mn) aa
 have rn:R≠0:=mul_ne_zero ma en
 have rd:(R.natDegree:ℤ)<=t+(E.natDegree:ℤ):=by
  unfold R
  rw[natDegree_mul ma en,natDegree_mul (C_ne_zero.mpr mn) aa,natDegree_C]
  omega
 have rv (x:F):mult x R=mult x a+mult x E:=by
  unfold R
  rw[mult_mul _ ma en,mult_mul _ (C_ne_zero.mpr mn) aa,kYu,zero_add]
 have nn:M≠0:=by intro z;apply one;rw[z,coeff_zero]
 have pc (x:F):Site.kPB (mult x (M)) (mult x a) (mult x E) (mult x A) (mult x B):=by
  have h:=kYw x rn (pow_ne_zero 4 an) (mul_ne_zero nn (pow_ne_zero 4 bn)) pell
  rw[rv,mult_pow _ an,mult_mul _ nn (pow_ne_zero 4 bn),mult_pow _ bn] at h
  exact ⟨h.2,h.1⟩
 obtain ⟨_,sdeg,c,c2⟩:=Jet73.prep lin one (show R=A^4+M*B^4 from pell) bn
 have flat:hasseD 1 A B=0:=by
  by_contra nz
  have firstAux (x:F) (_:x∈s):(mult x δ+2*mult x O)+2*mult x P<=2*mult x (hasseD 1 A B):=by
   obtain ⟨h,r,y,p⟩:=sites x
   exact p.first75 (tr x) (pc x) _ (kYt _ _) (Jet73.w_order x A B 1 nz)
  have first:=Finset.sum_le_sum firstAux
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at first
  have ab:=sum_bound (hasseD 1 A B) s
  specialize sdeg 1
  clear * - first small ab sdeg rd
  omega
 have parity (x:F):=(Jet73.pair x an bn flat)
 have wn:hasseD 2 A B≠0:=by
  intro z
  have wzAux (x:F) (_:x∈s):12*(mult x δ+2*mult x O)+24*mult x P<=10*mult x A+8*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
   obtain ⟨h,r,y,p⟩:=sites x
   exact p.uD1z (tr x) (pc x) (parity x) (Jet73.w_zero x an bn z)
  have wz:=Finset.sum_le_sum wzAux
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at wz
  linarith only[wz,nw,su,es,ms,ls]
 let G:=B*R^2
 have gn:G≠0:=mul_ne_zero bn (pow_ne_zero 2 rn)
 have gf:(A*G).derivative=0:=Jet73.flat_prod R flat
 have gv (x:F):mult x G=mult x B+2*(mult x a+mult x E):=by
  unfold G;rw[mult_mul _ bn (pow_ne_zero 2 rn),mult_pow _ rn,rv];norm_num
 have kn:Jet73.knot (C c^2) A G≠0:=by
  intro z
  have kzAux (x:F) (_:x∈s):7*(mult x δ+2*mult x O)+12*mult x P<=6*mult x A+2*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
   obtain ⟨h,r,y,p⟩:=sites x
   refine p.uCRw (tr x) (pc x) (parity x) ?_ ?_ ?_
   ·rw[←gv];exact fun h=>Jet73.knot_ne x an gn gf _ h z
   ·rw[←gv];exact fun h=>Jet73.kPF x an gn gf _ (.inl h) z
   ·rw[←gv];exact fun h=>Jet73.kPF x an gn gf _ (.inr h) z
  have kz:=Finset.sum_le_sum kzAux
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at kz
  linarith only[kz,nk,su,es,ms,ls]
 have advAux (x:F) (_:x∈s):9*(mult x δ+2*mult x O)+16*mult x P<=8*mult x A+4*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
  obtain ⟨h,r,y,p⟩:=sites x
  exact p.adv73 (tr x) (pc x) (parity x)
 have adv:=Finset.sum_le_sum advAux
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at adv
 have wkAux (x:F) (_:x∈s):856*(mult x δ+2*mult x O)+1950*mult x P<=635*mult x A+148*mult x E+142*(if x∈marked then 1 else 0:ℤ)+335*mult x L+109*mult x (hasseD 2 A B)+50*mult x (Jet73.knot (C c^2) A G):=by
  obtain ⟨h,r,y,p⟩:=sites x
  have hk:=Jet73.knot_order x an gn gf _ kn
  have a9:=Jet73.knot_sym x an gn gf _ kn
  have a8:=Jet73.kPr x an gn gf _ kn
  have a7:=Jet73.kPs x an gn gf _ kn
  have ai:=Jet73.kPA x an gn gf _ kn
  rw[gv,←add_assoc (2*mult x A) (mult x B)] at hk a9 a8 a7 ai
  exact p.wk74 (tr x) (pc x) (parity x) (kYt _ _) (Jet73.w_order x A B 2 wn)
   (Jet73.kPE x an bn flat wn) (kYt _ _)
   (fun hle=>hk.elim id (fun h=>False.elim (by omega))) a9 a8 a7 ai
 have wk:=Finset.sum_le_sum wkAux
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at wk
 have aj:=sum_bound (hasseD 2 A B) s
 have ak:=sum_bound (Jet73.knot (C c^2) A G) s
 have dk:2*(Jet73.knot (C c^2) A G).natDegree<=2*A.natDegree+5*R.natDegree:=
  Jet73.kPG c A B R c2 sdeg
 specialize sdeg 2
 have done:=final (by linarith only[adv,su,es,ls,ms]) (hasseD 2 A B).natDegree
  (Jet73.knot (C c^2) A G).natDegree (by omega) (by omega)
 linarith only[done,wk,aj,ak,su,es,ms,ls]
theorem zmN (i:K →+* F) (T₀:K[X]) (input:YSi T₀ /\T₀.coeff 1≠0) (δ L O E a A B:F[X]) (μ:F) (marked:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.kPC t L.natDegree marked.card v)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P->mult x P=1/\1<=mult x B/\
   3+mult x O<=mult x E/\2*mult x a+2*mult x O<=mult x E/\mult x (T₀.map i)=1/\1<=mult x a)
  (sites: ∀ x:F,∃ h r y:ℤ,
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 have base:=Jet73.kPD i T₀ input
 exact zmM (T₀.map i) δ L O E a A B μ marked an bn aa en mn base.1 base.2
  pell cap top ad upper mark P degP triple sites
theorem zmO (R:K[X]->Prop)
 (h:∀T₀:K[X],YSi T₀ /\T₀.coeff 1≠0->R T₀): R Ndom:=
 by
  have g (k:ℕ) (hk:k<=21):R (YSm k hk):=
   h _ (uzT k hk)
  exact Eq.mp (congrArg R upX) (g 21 le_rfl)
def zmL (i:K →+* F) (T₀:K[X]):Prop:=
 ∀ (δ L O E a A B:F[X]) (μ:F) (marked:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.kPC t L.natDegree marked.card v)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P->mult x P=1/\1<=mult x B/\
   3+mult x O<=mult x E/\2*mult x a+2*mult x O<=mult x E/\mult x (T₀.map i)=1/\1<=mult x a)
  (sites: ∀ x:F,∃ h r y:ℤ,
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)),False
theorem K97 (i:K →+* F):zmL i Ndom:=by
 apply zmO (zmL i)
 intro T₀ u
 exact @zmN F _ _ _ i T₀ u
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
