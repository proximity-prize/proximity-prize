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
  (∑ x∈s,mult x P)≤(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (uj9 P s))
omit [CharP F 2] in
private theorem sum_exact (P:F[X]) (s:Finset F) (ss:P.roots.toFinset ⊆ s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only [mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=> (n:ℤ)) (ujo P s ss)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private theorem sum_mark (marked s:Finset F):
  (∑ x∈s,(if x∈marked then 1 else 0:ℤ))≤(marked.card:ℤ):=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have ss:(s.filter fun x=> x∈marked) ⊆ marked:=fun x hx=> (Finset.mem_filter.mp hx).2
 have sm':=Finset.card_le_card ss
 omega
set_option maxHeartbeats 1950000 in
theorem uCN7 (M:F[X]) (mdegree:M.natDegree=2097152) (δ L O E a A B:F[X]) (μ:F) (marked good:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (lin:∀n, (M).coeff n≠0 → ∃r:ℕ, n=2^r) (one:(M).coeff 1≠0)
  (pell:C μ*a*E=A^4+M*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T≤t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)≤t)
  (upper:4*(A.natDegree:ℤ)+3*T≤2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.Band t L.natDegree marked.card v good.card)
  (budgetPoly:F[X]) (bh:2*(budgetPoly.natDegree:ℤ)+T≤2*t+2*L.natDegree)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P→ mult x P=1∧1≤mult x B ∧
   3+mult x O≤mult x E∧mult x (M)=1∧1≤mult x a ∧ 2*mult x a+2*mult x O≤mult x E)
  (seat:∀ x:F,mult x (M)=1 → mult x L=0 → mult x a=1 → mult x E=0 → mult x A=2 → mult x δ≤4 → x∈good)
  (sites: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x budgetPoly ∧
   Site (mult x δ) h (mult x E) (mult x (M)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 let s:=δ.roots.toFinset ∪ O.roots.toFinset ∪ P.roots.toFinset
 have ds:=sum_exact δ s (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
 have os:=sum_exact O s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
 have ps:=sum_exact P s Finset.subset_union_right
 have es:=sum_bound E s
 have ms:=sum_mark marked s
 have gs:=sum_mark good s
 have su:=sum_bound A s

 have ls:=sum_bound L s
 have tr (x:F):Site.u3k (mult x B) (mult x O) (mult x E) (mult x (M)) (mult x a) (mult x P):=
  (uABH x P).eq_or_lt.imp Eq.symm (fun h=>by
   obtain ⟨u,b,c,d,e,_⟩:=triple x h
   exact ⟨u,b,c,d,e⟩)
 have extra (x:F) (h:mult x P=1):2*mult x a+2*mult x O≤mult x E:=
  (triple x (by omega)).2.2.2.2.2
 have domAux (x:F) (_:x∈s):(mult x δ+2*mult x O)≤mult x A:=by
  obtain ⟨h,r,y,hZ,p⟩:=sites x
  exact p.dom73
 have dom:=Finset.sum_le_sum domAux
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at dom
 have remAux (x:F) (_:x∈s):5*(mult x δ+2*mult x O)+12*mult x P≤4*mult x A+4*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
  obtain ⟨h,r,y,hZ,p⟩:=sites x
  exact p.rem73 (tr x)
 have rem:=Finset.sum_le_sum remAux
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at rem

 let R:=C μ*a*E
 have ma:=mul_ne_zero (C_ne_zero.mpr mn) aa
 have rn:R≠0:=mul_ne_zero ma en
 have rd:(R.natDegree:ℤ)≤t+(E.natDegree:ℤ):=by
  unfold R
  rw[natDegree_mul ma en,natDegree_mul (C_ne_zero.mpr mn) aa,natDegree_C]
  omega
 have rv (x:F):mult x R=mult x a+mult x E:=by
  unfold R
  rw[mult_mul _ ma en,mult_mul _ (C_ne_zero.mpr mn) aa,mult_C,zero_add]
 have nn:M≠0:=by intro z;apply one;rw[z,coeff_zero]
 have main:2097152+4*B.natDegree≤4*A.natDegree:=by
  have eq:M*B^4=R-A^4:=by unfold R;rw[pell,add_sub_cancel_left]
  have bd:=natDegree_sub_le R (A^4)
  rw[←eq,natDegree_mul nn (pow_ne_zero _ bn),mdegree,natDegree_pow,natDegree_pow] at bd
  have lt:=Jet73.short78 cap mark (Int.natCast_nonneg _)
  clear * - lt rd bd
  omega
 obtain ⟨small,nw,nk,final⟩:=Jet73.gate cap top upper mark (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (by omega) (dom.trans su) (by linarith only [rem,es,ms,ls,su])
 have pc (x:F):Site.uADE (mult x (M)) (mult x a) (mult x E) (mult x A) (mult x B):=by
  have h:=uA9H x rn (pow_ne_zero 4 an) (mul_ne_zero nn (pow_ne_zero 4 bn)) pell
  rw[rv,mult_pow _ an,mult_mul _ nn (pow_ne_zero 4 bn),mult_pow _ bn] at h
  exact ⟨h.2,h.1⟩
 obtain ⟨_,sdeg,sdeg75,c,c2⟩:=Jet73.prep lin one (show R=A^4+M*B^4 from pell) bn
 have flat:hasseD 1 A B=0:=by
  by_contra nz
  have firstAux (x:F) (_:x∈s):2*(mult x δ+2*mult x O)+5*mult x P≤mult x E+(if x∈marked then 1 else 0:ℤ)+mult x L+3*mult x (hasseD 1 A B):=by
   obtain ⟨h,r,y,hZ,p⟩:=sites x
   exact p.first75 (tr x) (pc x) (uABH _ _) (Jet73.w_order x A B 1 nz)
  have first:=Finset.sum_le_sum firstAux
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at first
  have top1:=sum_bound (hasseD 1 A B) s
  specialize sdeg 1
  clear * - first small top1 sdeg rd es ms ls
  omega

 have parity (x:F):=(Jet73.pair x an bn flat)
 have wn:hasseD 2 A B≠0:=by
  intro z
  have wzAux (x:F) (_:x∈s):12*(mult x δ+2*mult x O)+25*mult x P≤10*mult x A+8*mult x E+2*(if x∈marked then 1 else 0:ℤ)+2*mult x L:=by
   obtain ⟨h,r,y,hZ,p⟩:=sites x
   exact p.uD1z (tr x) (pc x) (parity x) (Jet73.w_zero x an bn z) (extra x)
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
  have kzAux (x:F) (_:x∈s):20*(mult x δ+2*mult x O)+33*mult x P≤16*mult x A+6*mult x E+6*(if x∈marked then 1 else 0:ℤ)+(if x∈good then 1 else 0:ℤ)+mult x budgetPoly:=by
   obtain ⟨h,r,y,hZ,p⟩:=sites x
   rw[←hZ]
   have hit : mult x M=1 → mult x L=0 → mult x a=1 → mult x E=0 → mult x A=2 → mult x δ≤4 → 1≤(if x∈good then 1 else 0:ℤ):=by
    intro i j k q u v;rw[if_pos (seat x i j k q u v)]
   refine p.offK78 (by split<;>omega) hit (tr x) (pc x) (parity x) (extra x) ?_ ?_ ?_ ?_ ?_
   ·rw[←gv];exact fun h=>Jet73.knot_ne x an gn gf _ h z
   ·rw[←gv];exact fun h=>Jet73.uA2n x an gn gf _ (.inl h) z
   ·rw[←gv];exact fun h=>Jet73.uA2n x an gn gf _ (.inr h) z
   ·rw[←gv];exact fun h=>Jet73.knot76 x an gn gf _ (.inl h) z
   ·rw[←gv];exact fun h=>Jet73.knot76 x an gn gf _ (.inr h) z
  have kz:=Finset.sum_le_sum kzAux
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at kz
  have zs:=sum_bound budgetPoly s
  specialize nk _ bh
  linarith only[kz,nk,su,es,ms,gs,zs]
 have wkAux (x:F) (_:x∈s):24*(mult x δ+2*mult x O)+77*mult x P≤
     8*(if x∈marked then 1 else 0:ℤ)+(if x∈good then 1 else 0:ℤ)+9*mult x L+
      12*mult x (hasseD 2 A B)+5*mult x (Jet73.knot (C c^2) A G)+9*mult x budgetPoly:=by
  obtain ⟨h,r,y,hZ,p⟩:=sites x
  rw[←hZ]
  have hk:=Jet73.knot_order x an gn gf _ kn
  have up:=Jet73.liftEight77 x gn gf _ kn
  rw[gv] at up
  have hks:=Jet73.knot_sym x an gn gf _ kn
  rw[gv,←add_assoc (2*mult x A) (mult x B)] at hk hks
  have hit : mult x M=1 → mult x L=0 → mult x a=1 → mult x E=0 → mult x A=2 → mult x δ≤4 → 1≤(if x∈good then 1 else 0:ℤ):=by
   intro i j k q u v;rw[if_pos (seat x i j k q u v)]
  exact p.wk78 (by split<;>omega) hit (tr x) (pc x) (parity x) (extra x) (uABH _ _) (Jet73.w_order x A B 2 wn)
   (Jet73.w_mod4 x an bn flat wn) (uABH _ _)
   (fun hle=>hk.elim id (fun h=>False.elim (by omega))) hks up
 have wk:=Finset.sum_le_sum wkAux
 simp only[Finset.sum_add_distrib,← Finset.mul_sum,ds,os,ps,degP] at wk
 have bd2:=sum_bound (hasseD 2 A B) s
 have bd4:=sum_bound (Jet73.knot (C c^2) A G) s
 have dk:4*(Jet73.knot (C c^2) A G).natDegree≤4*A.natDegree+4*B.natDegree+9*R.natDegree:=
  Jet73.uBkv c A B R c2 sdeg75
 specialize sdeg75 2
 have done:=final.2 (hasseD 2 A B).natDegree
  (Jet73.knot (C c^2) A G).natDegree budgetPoly.natDegree (by omega) (by omega) bh
 have zs:=sum_bound budgetPoly s
 linarith only[done,wk,bd2,bd4,ms,gs,ls,zs]
theorem uCN8 (i:K →+* F) (T₀:K[X]) (input:IsLinearized T₀ ∧ T₀.coeff 1≠0) (mdegree:T₀.natDegree=2097152) (δ L O E a A B:F[X]) (μ:F) (marked good:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T≤t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)≤t)
  (upper:4*(A.natDegree:ℤ)+3*T≤2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.Band t L.natDegree marked.card v good.card)
  (budgetPoly:F[X]) (bh:2*(budgetPoly.natDegree:ℤ)+T≤2*t+2*L.natDegree)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P→ mult x P=1∧1≤mult x B ∧
   3+mult x O≤mult x E∧mult x (T₀.map i)=1∧1≤mult x a ∧ 2*mult x a+2*mult x O≤mult x E)
  (seat:∀ x:F,mult x (T₀.map i)=1 → mult x L=0 → mult x a=1 → mult x E=0 → mult x A=2 → mult x δ≤4 → x∈good)
  (sites: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x budgetPoly ∧
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)):
  False:=by
 have base:=Jet73.moveLin i T₀ input
 exact uCN7 (T₀.map i) (by rw[natDegree_map];exact mdegree) δ L O E a A B μ marked good an bn aa en mn base.1 base.2
  pell cap top ad upper mark budgetPoly bh P degP triple seat sites

/-- Use the identity for all prefix subspaces before setting k = 21.
This keeps the large product defining the locator out of the reduction. -/
theorem uD0b (R:K[X] → Prop)
 (h:∀T₀:K[X],IsLinearized T₀ ∧ T₀.coeff 1≠0 → R T₀): R Ndom:=
 by
  have g (k:ℕ) (hk:k≤21):R (subDomPoly k hk):=
   h _ (uzT k hk)
  exact Eq.mp (congrArg R upX) (g 21 le_rfl)
def uAol (i:K →+* F) (T₀:K[X]):Prop:=
 ∀ (δ L O E a A B:F[X]) (μ:F) (marked good:Finset F)
  (an:A≠0) (bn:B≠0) (aa:a≠0) (en:E≠0) (mn:μ≠0)
  (pell:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}
  (cap:Caps t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T≤t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)≤t)
  (upper:4*(A.natDegree:ℤ)+3*T≤2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (mark:Jet73.Band t L.natDegree marked.card v good.card)
  (budgetPoly:F[X]) (bh:2*(budgetPoly.natDegree:ℤ)+T≤2*t+2*L.natDegree)
  (P:F[X]) (degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P→ mult x P=1∧1≤mult x B ∧
   3+mult x O≤mult x E∧mult x (T₀.map i)=1∧1≤mult x a ∧ 2*mult x a+2*mult x O≤mult x E)
  (seat:∀ x:F,mult x (T₀.map i)=1 → mult x L=0 → mult x a=1 → mult x E=0 → mult x A=2 → mult x δ≤4 → x∈good)
  (sites: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x budgetPoly ∧
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈marked then 1 else 0)), False
theorem uAHq (i:K →+* F) : uAol i Ndom:=by
 refine uD0b (fun M=> M.natDegree=2097152 → uAol i M) ?_ ucP.udu
 intro T₀ u md
 exact @uCN8 F _ _ _ i T₀ u md
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
