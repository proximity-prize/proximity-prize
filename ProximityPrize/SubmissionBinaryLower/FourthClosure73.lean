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
attribute [local irreducible] jF
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
local notation "K" => BinaryIRSProfile.Field
omit [CharP F 2] [IsAlgClosed F] in
private lemma bmq(P:F[X])(s:Finset F):
  (∑ x∈s,mult x P)<=(P.natDegree:ℤ):=by
 simpa only[mult,Nat.cast_sum] using
  (Int.ofNat_le.mpr (uj9 P s))
omit [CharP F 2] in
private lemma cch(P:F[X])(s:Finset F)(a:P.roots.toFinset⊆s):
  (∑ x∈s,mult x P)=(P.natDegree:ℤ):=by
 simpa only[mult,Nat.cast_sum] using
  congrArg (fun n:ℕ=>(n:ℤ)) (ujo P s a)
omit [Field F] [CharP F 2] [IsAlgClosed F] in
private lemma bdj(a s:Finset F):
  (∑ x∈s,(if x∈a then 1 else 0:ℤ))<=(a.card:ℤ):=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have d:(s.filter fun x=>x∈a)⊆a:=fun x b=>(Finset.mem_filter.mp b).2
 have c:=Finset.card_le_card d
 omega
set_option maxHeartbeats 1950000 in
lemma lWK(M:F[X])(Q:M.natDegree=2097152)(δ L O E a A B:F[X])(μ:F)(g m:Finset F)
  (J:A≠0)(U:B≠0)(aa:a≠0)(en:E≠0)(mn:μ≠0)
  (wq:∀n,(M).coeff n≠0 -> ∃r:ℕ,n=2^r)(wj:(M).coeff 1≠0)
  (S:C μ*a*E=A^4+M*B^4)
  {t v T:ℤ}
  (cap:a0k t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (we:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (wa:ayo.cB7 t L.natDegree g.card v m.card)
  (f:F[X])(bh:2*(f.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (P:F[X])(o:(P.natDegree:ℤ)=v)
  (H:∀x:F,0<mult x P->mult x P=1/\1<=mult x B /\
   3+mult x O<=mult x E/\mult x (M)=1/\1<=mult x a/\2*mult x a+2*mult x O<=mult x E)
  (wb:∀ x:F,mult x (M)=1->mult x L=0->mult x a=1->mult x E=0->mult x A=2->mult x δ<=4->x∈m)
  (l: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x f /\
   Site (mult x δ) h (mult x E) (mult x (M)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈g then 1 else 0)):
  False:=by
 let s:=δ.roots.toFinset∪O.roots.toFinset∪P.roots.toFinset
 have ds:=cch δ s (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
 have os:=cch O s (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
 have ps:=cch P s Finset.subset_union_right
 have es:=bmq E s
 have ms:=bdj g s
 have gs:=bdj m s
 have su:=bmq A s
 have ls:=bmq L s
 have tr (x:F):Site.u3k (mult x B) (mult x O) (mult x E) (mult x (M)) (mult x a) (mult x P):=
  (cLJ x P).eq_or_lt.imp Eq.symm (fun h=>by
   obtain⟨u,b,c,d,e,_⟩:=H x h
   exact⟨u,b,c,d,e⟩)
 have D (x:F)(h:mult x P=1):2*mult x a+2*mult x O<=mult x E:=
  (H x (by omega)).2.2.2.2.2
 have V (x:F)(_:x∈s):(mult x δ+2*mult x O)<=mult x A:=by
  obtain⟨h,r,y,hZ,p⟩:=l x
  exact p.cAh
 have wh:=Finset.sum_le_sum V
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,o] at wh
 have W (x:F)(_:x∈s):5*(mult x δ+2*mult x O)+12*mult x P<=4*mult x A+4*mult x E+2*(if x∈g then 1 else 0:ℤ)+2*mult x L:=by
  obtain⟨h,r,y,hZ,p⟩:=l x
  exact p.cBK (tr x)
 have wl:=Finset.sum_le_sum W
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,o] at wl
 let R:=C μ*a*E
 have ma:=mul_ne_zero (C_ne_zero.mpr mn) aa
 have rn:R≠0:=mul_ne_zero ma en
 have rd:(R.natDegree:ℤ)<=t+(E.natDegree:ℤ):=by
  unfold R
  rw[natDegree_mul ma en,natDegree_mul (C_ne_zero.mpr mn) aa,natDegree_C]
  omega
 have rv (x:F):mult x R=mult x a+mult x E:=by
  unfold R
  rw[aS0 _ ma en,aS0 _ (C_ne_zero.mpr mn) aa,gar,zero_add]
 have nn:M≠0:=by intro z;apply wj;rw[z,coeff_zero]
 have wr:2097152+4*B.natDegree<=4*A.natDegree:=by
  have eq:M*B^4=R-A^4:=by unfold R;rw[S,add_sub_cancel_left]
  have bd:=natDegree_sub_le R (A^4)
  rw[<-eq,natDegree_mul nn (pow_ne_zero _ U),Q,natDegree_pow,natDegree_pow] at bd
  have lt:=ayo.ey2 cap wa (Int.natCast_nonneg _)
  clear*-lt rd bd
  omega
 obtain⟨small,nw,nk,final⟩:=ayo.gate cap top we wa (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (by omega) (wh.trans su) (by linarith only[wl,es,ms,ls,su])
 have pc (x:F):Site.cML (mult x (M)) (mult x a) (mult x E) (mult x A) (mult x B):=by
  have h:=hBC x rn (pow_ne_zero 4 J) (mul_ne_zero nn (pow_ne_zero 4 U)) S
  rw[rv,bO0 _ J,aS0 _ nn (pow_ne_zero 4 U),bO0 _ U] at h
  exact⟨h.2,h.1⟩
 obtain⟨_,sdeg,sdeg75,c,c2⟩:=ayo.eaQ wq wj (show R=A^4+M*B^4 from S) U
 have N:Ny 1 A B=0:=by
  by_contra nz
  have I (x:F)(_:x∈s):2*(mult x δ+2*mult x O)+5*mult x P<=mult x E+(if x∈g then 1 else 0:ℤ)+mult x L+3*mult x (Ny 1 A B):=by
   obtain⟨h,r,y,hZ,p⟩:=l x
   exact p.iWe (tr x) (pc x) (cLJ _ _) (ayo.f4m x A B 1 nz)
  have first:=Finset.sum_le_sum I
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,o] at first
  have wm:=bmq (Ny 1 A B) s
  specialize sdeg 1
  clear*-first small wm sdeg rd es ms ls
  omega
 have w (x:F):=(ayo.pair x J U N)
 have wn:Ny 2 A B≠0:=by
  intro z
  have wg (x:F)(_:x∈s):12*(mult x δ+2*mult x O)+26*mult x P<=10*mult x A+8*mult x E+2*mult x L:=by
   obtain⟨h,r,y,hZ,p⟩:=l x
   exact p.mf6 (tr x) (pc x) (w x) (ayo.jeh x J U z) (D x)
  have wz:=Finset.sum_le_sum wg
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,o] at wz
  linarith only[wz,nw,su,es,ms,ls]
 let G:=B*R^2
 have gn:G≠0:=mul_ne_zero U (pow_ne_zero 2 rn)
 have gf:(A*G).derivative=0:=ayo.iF0 R N
 have gv (x:F):mult x G=mult x B+2*(mult x a+mult x E):=by
  unfold G;rw[aS0 _ U (pow_ne_zero 2 rn),bO0 _ rn,rv];norm_num
 have kn:ayo.at3 (C c^2) A G≠0:=by
  intro z
  have wd (x:F)(_:x∈s):20*(mult x δ+2*mult x O)+33*mult x P<=16*mult x A+6*mult x E+6*(if x∈g then 1 else 0:ℤ)+(if x∈m then 1 else 0:ℤ)+mult x f:=by
   obtain⟨h,r,y,hZ,p⟩:=l x
   rw[<-hZ]
   have wc:mult x M=1->mult x L=0->mult x a=1->mult x E=0->mult x A=2->mult x δ<=4->1<=(if x∈m then 1 else 0:ℤ):=by
    intro i j k q u v;rw[if_pos (wb x i j k q u v)]
   refine p.i97 (by split<;>omega) wc (tr x) (pc x) (w x) (D x) ?_ ?_ ?_ ?_ ?_
   ·rw[<-gv];exact fun h=>ayo.iWC x J gn gf _ h z
   ·rw[<-gv];exact fun h=>ayo.hzk x J gn gf _ (.inl h) z
   ·rw[<-gv];exact fun h=>ayo.hzk x J gn gf _ (.inr h) z
   ·rw[<-gv];exact fun h=>ayo.gae x J gn gf _ (.inl h) z
   ·rw[<-gv];exact fun h=>ayo.gae x J gn gf _ (.inr h) z
  have kz:=Finset.sum_le_sum wd
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,o] at kz
  have zs:=bmq f s
  specialize nk _ bh
  linarith only[kz,nk,su,es,ms,gs,zs]
 have wf (x:F)(_:x∈s):6*(mult x δ+2*mult x O)+18*mult x P<=
     3*(if x∈g then 1 else 0:ℤ)+(if x∈m then 1 else 0:ℤ)+
      3*mult x (Ny 2 A B)+mult x (ayo.at3 (C c^2) A G)+2*mult x f+2*mult x E:=by
  obtain⟨h,r,y,hZ,p⟩:=l x
  rw[<-hZ]
  have hk:=ayo.fOb x J gn gf _ kn
  have up:=ayo.isO x gn gf _ kn
  rw[gv] at up
  have wi:=ayo.iNi x J gn gf _ kn
  rw[gv,<-add_assoc (2*mult x A) (mult x B)] at hk wi
  have wc:mult x M=1->mult x L=0->mult x a=1->mult x E=0->mult x A=2->mult x δ<=4->1<=(if x∈m then 1 else 0:ℤ):=by
   intro i j k q u v;rw[if_pos (wb x i j k q u v)]
  exact p.m1A (by split<;>omega) wc (tr x) (pc x) (w x) (D x) (cLJ _ _) (ayo.f4m x A B 2 wn)
   (ayo.jeg x J U N wn) (cLJ _ _)
   (fun ws=>hk.elim id (fun h=>False.elim (by omega))) wi up
 have wk:=Finset.sum_le_sum wf
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,ds,os,ps,o] at wk
 have wo:=bmq (Ny 2 A B) s
 have wp:=bmq (ayo.at3 (C c^2) A G) s
 have dk:4*(ayo.at3 (C c^2) A G).natDegree<=4*A.natDegree+4*B.natDegree+9*R.natDegree:=
  ayo.luZ c A B R c2 sdeg75
 specialize sdeg75 2
 have done:=final.2 (Ny 2 A B).natDegree
  (ayo.at3 (C c^2) A G).natDegree f.natDegree (by omega) (by omega) bh
 have zs:=bmq f s
 linarith only[done,wk,wo,wp,ms,gs,es,zs]
lemma lWL(i:K →+* F)(T₀:K[X])(j:aSD T₀ /\ T₀.coeff 1≠0)(e:T₀.natDegree=2097152)(δ L O E a A B:F[X])(μ:F)(c d:Finset F)
  (u:A≠0)(z:B≠0)(q:a≠0)(D:E≠0)(G:μ≠0)
  (o:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}
  (cap:a0k t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (s:(a.natDegree:ℤ)<=t)
  (l:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (n:ayo.cB7 t L.natDegree c.card v d.card)
  (b:F[X])(w:2*(b.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (P:F[X])(m:(P.natDegree:ℤ)=v)
  (f:∀x:F,0<mult x P->mult x P=1/\1<=mult x B /\
   3+mult x O<=mult x E/\mult x (T₀.map i)=1/\1<=mult x a/\2*mult x a+2*mult x O<=mult x E)
  (p:∀ x:F,mult x (T₀.map i)=1->mult x L=0->mult x a=1->mult x E=0->mult x A=2->mult x δ<=4->x∈d)
  (k: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x b /\
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈c then 1 else 0)):
  False:=by
 have g:=ayo.iW9 i T₀ j
 exact lWK (T₀.map i) (by rw[natDegree_map];exact e) δ L O E a A B μ c d u z q D G g.1 g.2
  o cap top s l n b w P m f p k
lemma meU(R:K[X]->Prop)
 (h:∀T₀:K[X],aSD T₀ /\ T₀.coeff 1≠0->R T₀):R jF:=
 by
  have g (k:ℕ)(hk:k<=21):R (aM4 k hk):=
   h _ (uzT k hk)
  exact Eq.mp (congrArg R upX) (g 21 le_rfl)
def hEl(i:K →+* F)(T₀:K[X]):Prop:=
 ∀ (δ L O E a A B:F[X])(μ:F)(aZL good:Finset F)
  (an:A≠0)(bn:B≠0)(aa:a≠0)(en:E≠0)(mn:μ≠0)
  (pell:C μ*a*E=A^4+T₀.map i*B^4)
  {t v T:ℤ}
  (cap:a0k t L.natDegree v δ.natDegree O.natDegree T E.natDegree)
  (top:2*T<=t+(L.natDegree:ℤ))
  (ad:(a.natDegree:ℤ)<=t)
  (upper:4*(A.natDegree:ℤ)+3*T<=2*(δ.natDegree:ℤ)+4*((L.natDegree:ℤ)+O.natDegree)+4*t)
  (HO:ayo.cB7 t L.natDegree aZL.card v good.card)
  (budgetPoly:F[X])(bh:2*(budgetPoly.natDegree:ℤ)+T<=2*t+2*L.natDegree)
  (P:F[X])(degP:(P.natDegree:ℤ)=v)
  (triple:∀x:F,0<mult x P->mult x P=1/\1<=mult x B /\
   3+mult x O<=mult x E/\mult x (T₀.map i)=1/\1<=mult x a/\2*mult x a+2*mult x O<=mult x E)
  (seat:∀ x:F,mult x (T₀.map i)=1->mult x L=0->mult x a=1->mult x E=0->mult x A=2->mult x δ<=4->x∈good)
  (GA: ∀ x:F,∃ h r y:ℤ,h+mult x L=mult x budgetPoly /\
   Site (mult x δ) h (mult x E) (mult x (T₀.map i)) (mult x L)
    (mult x O) (mult x a) r (mult x A) (mult x B) y (if x∈aZL then 1 else 0)),False
lemma k3H(i:K →+* F):hEl i jF:=by
 refine meU (fun M=>M.natDegree=2097152->hEl i M) ?_ Hv.UZ
 intro a u b
 exact @lWL F _ _ _ i a u b
